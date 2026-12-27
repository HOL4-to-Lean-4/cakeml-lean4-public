import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.Semantics.LabSem
import CakeML.Compiler.Encoders.Asm.AsmProps

namespace Aux.M17PartF
open HOL
open Classical

theorem every_reverse {α : Type} (p : α → Prop) (xs : List α) :
    EVERY p xs.reverse = EVERY p xs := by
  have app (ys zs : List α) : EVERY p (ys ++ zs) = (EVERY p ys ∧ EVERY p zs) := by
    induction ys <;> simp [EVERY, *, and_assoc]
  induction xs <;> simp [EVERY, *, and_comm]

theorem sum_reverse (xs : List Nat) : SUM xs.reverse = SUM xs := by
  have app (ys zs : List Nat) : SUM (ys ++ zs) = SUM ys + SUM zs := by
    induction ys <;> simp [SUM, *, Nat.add_assoc]
  induction xs <;> simp [SUM, *, Nat.add_comm]

open labLang (line Label Asm LabAsm)
open lab_to_target (lines_upd_lab_len)
open labSem (is_Label)

theorem even_iff (n : Nat) : EVEN n ↔ n % 2 = 0 := by
  induction n with
  | zero => simp [EVEN]
  | succ n ih => rw [EVEN, ih]; omega

theorem even_round (p : Nat) : EVEN (p + if EVEN p then 0 else 1) := by
  split <;> simp_all only [even_iff] <;> omega

theorem end_even (xs acc : List line) (p : Nat)
    (hn : ¬ NULL xs) (hl : is_Label (LAST xs)) :
    EVEN (lines_upd_lab_len p xs acc).2 := by
  induction xs generalizing p acc with
  | nil => exact False.elim (hn trivial)
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> simp [LAST, is_Label] at hl
      simpa only [lines_upd_lab_len] using even_round p
    | cons y ys =>
      rw [LAST] at hl
      cases x <;> rw [lines_upd_lab_len] <;> exact ih _ _ (by simp [NULL]) hl

theorem even_encode (c : asm.asm_config) (hc : asmProps.enc_ok c)
    (ha : c.code_alignment ≠ 0) (a : asm.asm) : EVEN (c.encode a).length := by
  rw [even_iff]
  apply Nat.mod_eq_zero_of_dvd
  refine Nat.dvd_trans ?_ (Nat.dvd_of_mod_eq_zero (hc.2.1 a).1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [hk, Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

def zeroPrefix (f : line → Nat) (xs : List line) : Prop :=
  ∀ n, (n < LENGTH xs ∧ ∀ m, m ≤ n → is_Label (EL m xs)) →
    ∀ m, m ≤ n → f (EL m xs) = 0

theorem prefix_cons (f : line → Nat) (x : line) (xs : List line) :
    zeroPrefix f (x :: xs) = (is_Label x → f x = 0 ∧ zeroPrefix f xs) := by
  apply propext
  constructor
  · intro h hx
    constructor
    · apply h 0 _ 0 (Nat.le_refl _)
      refine ⟨by simp [LENGTH], ?_⟩
      intro m hm
      obtain rfl : m = 0 := by omega
      exact hx
    · rintro n ⟨hn, hi⟩ m hm
      apply h (n + 1) _ (m + 1) (Nat.succ_le_succ hm)
      refine ⟨Nat.succ_lt_succ hn, ?_⟩
      rintro (_ | j) hj
      · exact hx
      · exact hi j (Nat.le_of_succ_le_succ hj)
  · rintro h n ⟨hn, hi⟩ m hm
    obtain ⟨hz, ht⟩ := h (hi 0 (Nat.zero_le n))
    cases m with
    | zero => exact hz
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        exact ht n ⟨Nat.lt_of_succ_lt_succ hn,
          fun j hj => hi (j+1) (Nat.succ_le_succ hj)⟩ m (Nat.le_of_succ_le_succ hm)

theorem exists_nonlabel (xs : List line) (h : ¬ EVERY is_Label xs) :
    EXISTS ((fun x => ¬x) ∘ is_Label) xs := by
  induction xs with
  | nil => exact False.elim (h trivial)
  | cons x xs ih =>
    by_cases hx : is_Label x
    · exact Or.inr (ih (fun ht => h ⟨hx, ht⟩))
    · exact Or.inl hx

theorem pad_length {α : Type} (nop bs : List α) (n : Nat)
    (hn : 0 < LENGTH nop) (hb : LENGTH bs ≤ n) :
    LENGTH (lab_to_target.pad_bytes bs n nop) = n := by
  have enough (m : Nat) : m ≤ (FLAT (REPLICATE m nop)).length := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      simp only [REPLICATE, FLAT, List.length_append]
      unfold LENGTH at hn
      omega
  unfold LENGTH at hb ⊢
  simp only [lab_to_target.pad_bytes, TAKE]
  split
  · omega
  · rw [List.length_take, List.length_append, Nat.min_eq_left]
    have := enough n
    omega

open lab_to_target (enc_lines_again sec_length)

/-- A line encoder that agrees with each single step also computes the result
    of the accumulator loop, including its final position and success flag. -/
theorem again_from_steps (labs : spt (spt Nat)) (ffis : List ffi.ffiname)
    (enc : asm.asm → List word8) (f : Nat → List line → List line × Prop)
    (empty : ∀ p, f p [] = ([], True))
    (step : ∀ p x xs, f p (x :: xs) =
      let (ys, q, ok) := enc_lines_again labs ffis p enc [x] ([], True)
      (ys ++ (f q xs).1, ok ∧ (f q xs).2))
    (p : Nat) (xs : List line) :
    enc_lines_again labs ffis p enc xs ([], True) =
      ((f p xs).1, sec_length (f p xs).1 p, (f p xs).2) := by
  have loop (ys : List line) (q : Nat) (acc : List line) (b : Prop) :
      enc_lines_again labs ffis q enc ys (acc, b) =
        (acc.reverse ++ (f q ys).1, sec_length (f q ys).1 q, b ∧ (f q ys).2) := by
    induction ys generalizing q acc b with
    | nil => simp [empty, enc_lines_again, sec_length]
    | cons y ys ih =>
      rw [step]
      cases y <;> simp only [enc_lines_again]
      all_goals try split
      all_goals simp [ih, sec_length, and_assoc]
  simpa using loop xs p [] True

end Aux.M17PartF
