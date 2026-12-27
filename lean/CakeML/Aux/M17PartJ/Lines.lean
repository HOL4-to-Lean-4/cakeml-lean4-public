import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.LabToTarget

namespace Aux.M17PartJ
open HOL

theorem sumRev (xs : List Nat) : SUM xs.reverse = SUM xs := by
  have snoc (ys : List Nat) (x : Nat) : SUM (ys ++ [x]) = SUM ys + x := by
    induction ys with
    | nil => simp [SUM]
    | cons y ys ih => simp [SUM, ih, Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, snoc, ih, SUM, Nat.add_comm]

theorem everyAppend {α : Type} (P : α → Prop) (xs ys : List α) :
    EVERY P (xs ++ ys) ↔ EVERY P xs ∧ EVERY P ys := by
  induction xs <;> simp_all [EVERY, and_assoc]

theorem everyRev {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs.reverse ↔ EVERY P xs := by
  induction xs <;> simp_all [everyAppend, EVERY, and_comm]

open labLang lab_to_target
open Classical
noncomputable section

-- Retain exactly the operands compared by line similarity.
def shape : line → line
  | Label k i _ => Label k i 0
  | Asm a _ _ => Asm a [] 0
  | LabAsm a _ _ _ => LabAsm a 0 [] 0

theorem shapeRel (R : line → line → Prop)
    (h : ∀ x y, R x y ↔ shape x = shape y) (xs ys : List line) :
    LIST_REL R xs ys ↔ xs.map shape = ys.map shape := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL]
  | cons x xs ih => cases ys <;> simp [LIST_REL, ih, h]

theorem mapAdd (nop : List word8) (xs : List line) :
    (add_nop nop xs).map shape = xs.map shape := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [add_nop, shape, ih]

theorem mapPad (nop : List word8) (xs acc : List line) :
    (pad_section nop xs acc).map shape = (acc.reverse ++ xs).map shape := by
  induction xs generalizing acc with
  | nil => simp [pad_section]
  | cons x xs ih =>
    cases x <;> simp [pad_section, ih, List.map_reverse, shape]
    split <;> simp [mapAdd]

theorem mapUpd (pos : Nat) (xs acc : List line) :
    (lines_upd_lab_len pos xs acc).1.map shape = (acc.reverse ++ xs).map shape := by
  induction xs generalizing pos acc with
  | nil => simp [lines_upd_lab_len]
  | cons x xs ih => cases x <;> simp [lines_upd_lab_len, ih, shape]

theorem mapEnc (labs : spt (spt Nat)) (ffis : List ffi.ffiname) (pos : Nat)
    (enc : asm.asm → List word8) (xs acc : List line) (ok : Prop) :
    (enc_lines_again labs ffis pos enc xs (acc, ok)).1.map shape =
      (acc.reverse ++ xs).map shape := by
  induction xs generalizing pos acc ok with
  | nil => simp [enc_lines_again]
  | cons x xs ih =>
    cases x <;> simp [enc_lines_again, ih, shape]
    split <;> simp [ih, shape]

end

open labProps labSem lab_filter

theorem extractShape (xs : List line) :
    extract_labels (xs.map shape) = extract_labels xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [shape, extract_labels, ih]

theorem locShape (l i k : Nat) (md : backend_common.metadata) (xs : List line)
    (ys : List sec) :
    loc_to_pc l i (Section k (xs.map shape) md :: ys) =
      loc_to_pc l i (Section k xs md :: ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    conv => lhs; rw [loc_to_pc.eq_def]
    conv => rhs; rw [loc_to_pc.eq_def]
    cases x <;> simp [shape, is_Label, ih]

theorem locTail (l i k : Nat) (md md' : backend_common.metadata) (xs : List line)
    (ys zs : List sec) (h : loc_to_pc l i ys = loc_to_pc l i zs) :
    loc_to_pc l i (Section k xs md :: ys) = loc_to_pc l i (Section k xs md' :: zs) := by
  induction xs with
  | nil =>
    conv => lhs; rw [loc_to_pc]
    conv => rhs; rw [loc_to_pc]
    simp only [h]
  | cons x xs ih =>
    conv => lhs; rw [loc_to_pc]
    conv => rhs; rw [loc_to_pc]
    simp only [ih]

theorem labelsShape (k : Nat) (xs : List line) :
    EVERY (sec_label_ok k) (xs.map shape) ↔ EVERY (sec_label_ok k) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [EVERY, shape, sec_label_ok, ih]

theorem labelsFilter (k : Nat) (xs : List line) :
    EVERY (sec_label_ok k) (FILTER not_skip xs) ↔ EVERY (sec_label_ok k) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [FILTER]
    split
    · simp only [EVERY, ih]
    · rename_i hn
      have hx : sec_label_ok k x := by
        cases x <;> simp [not_skip, sec_label_ok] at *
      simp only [EVERY, hx, true_and, ih]

theorem everyEncSec (enc : asm.asm → List word8) (Q : sec → Prop)
    (h : ∀ k xs md, Q (Section k xs md) →
      Q (Section k (xs.map (enc_line enc (enc (.Inst .Skip)).length)) md))
    (ss : List sec) : EVERY Q ss → EVERY Q (enc_sec_list enc ss) := by
  induction ss with
  | nil => exact id
  | cons x xs ih =>
    cases x
    intro hx
    exact ⟨h _ _ _ hx.1, ih hx.2⟩

theorem everyUpdSec (Q : sec → Prop)
    (h : ∀ p k xs md, Q (Section k xs md) →
      Q (Section k (lines_upd_lab_len p xs []).1 md))
    (pos : Nat) (ss : List sec) : EVERY Q ss → EVERY Q (upd_lab_len pos ss) := by
  induction ss generalizing pos with
  | nil => exact id
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      intro hx
      exact ⟨h pos k ls md hx.1, ih (lines_upd_lab_len pos ls []).2 hx.2⟩

theorem everyAgainSec (labs : spt (spt Nat)) (ffis : List ffi.ffiname)
    (enc : asm.asm → List word8) (Q : sec → Prop)
    (h : ∀ p k xs md, Q (Section k xs md) →
      Q (Section k (enc_lines_again labs ffis p enc xs ([], True)).1 md))
    (pos : Nat) (ss : List sec) :
    EVERY Q ss → EVERY Q (enc_secs_again pos labs ffis enc ss).1 := by
  induction ss generalizing pos with
  | nil => exact id
  | cons x xs ih =>
    cases x with
    | Section k ls md =>
      intro hx
      exact ⟨h pos k ls md hx.1, ih (enc_lines_again labs ffis pos enc ls ([], True)).2.1 hx.2⟩

theorem everyAgainLine (labs : spt (spt Nat)) (ffis : List ffi.ffiname)
    (enc : asm.asm → List word8) (P : line → Prop)
    (h : ∀ a w bs l w', P (LabAsm a w bs l) →
      let bs' := enc (lab_inst w' a)
      P (LabAsm a w' bs' (MAX bs'.length l)))
    (pos : Nat) (xs acc : List line) (ok : Prop) :
    EVERY P xs → EVERY P acc → EVERY P (enc_lines_again labs ffis pos enc xs (acc, ok)).1 := by
  induction xs generalizing pos acc ok with
  | nil =>
    intro _ ha
    exact (everyRev P acc).mpr ha
  | cons x xs ih =>
    intro hx ha
    cases x with
    | Label _ _ l | Asm _ _ l => exact ih (pos + l) _ ok hx.2 ⟨hx.1, ha⟩
    | LabAsm a w bs l =>
      simp only [enc_lines_again]
      split
      · exact ih _ _ _ hx.2 ⟨hx.1, ha⟩
      · exact ih _ _ _ hx.2 ⟨h a w bs l _ hx.1, ha⟩

theorem everyUpdLine (P : line → Prop)
    (h : ∀ k i l p, P (Label k i l) → P (Label k i (if EVEN p then 0 else 1)))
    (pos : Nat) (xs acc : List line) :
    EVERY P xs → EVERY P acc → EVERY P (lines_upd_lab_len pos xs acc).1 := by
  induction xs generalizing pos acc with
  | nil =>
    intro _ ha
    exact (everyRev P acc).mpr ha
  | cons x xs ih =>
    intro hx ha
    cases x with
    | Asm _ _ l | LabAsm _ _ _ l => exact ih (pos + l) _ hx.2 ⟨hx.1, ha⟩
    | Label k i l =>
      simp only [lines_upd_lab_len]
      exact ih _ _ hx.2 ⟨h k i l pos hx.1, ha⟩

theorem paddedLength {α : Type} (nop bs : List α) (l : Nat)
    (hn : LENGTH nop = 1) (hb : LENGTH bs ≤ l) :
    LENGTH (pad_bytes bs l nop) = l := by
  have copies (n : Nat) : (FLAT (REPLICATE n nop)).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [REPLICATE, FLAT, List.length_append, ih, show nop.length = 1 from hn]
      omega
  unfold LENGTH at *
  simp only [pad_bytes]
  split
  · omega
  · rw [TAKE, List.length_take, List.length_append, copies]
    omega

theorem lengthAdd (nop : List word8) (xs : List line)
    (hn : LENGTH nop = 1) (hx : ¬EVERY is_Label xs) :
    SUM (MAP line_length (add_nop nop xs)) = SUM (MAP line_length xs) + 1 := by
  induction xs with
  | nil => exact False.elim (hx trivial)
  | cons x xs ih =>
    cases x with
    | Label k i l =>
      simp only [EVERY, is_Label, true_and] at hx
      simp only [add_nop, MAP, List.map_cons, SUM] at *
      rw [ih hx, Nat.add_assoc]
    | Asm _ _ _ | LabAsm _ _ _ _ =>
      simp only [add_nop, MAP, List.map_cons, SUM, line_length, LENGTH,
        List.length_append, show nop.length = 1 from hn]
      omega

end Aux.M17PartJ
