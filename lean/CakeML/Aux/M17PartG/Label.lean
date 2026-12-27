import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Aux.PartA.Spt

open HOL labLang lab_to_target labProps labSem Classical

namespace Aux.M17PartG

theorem every_mem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem every_rev {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs.reverse ↔ EVERY P xs := by
  simp [every_mem]

theorem ends_lines (R : line → line → Prop)
    (hr : ∀ a b, R a b → is_Label a → is_Label b) (xs ys : List line)
    (h : LIST_REL R xs ys) (hx : ¬NULL xs ∧ is_Label (LAST xs)) :
    ¬NULL ys ∧ is_Label (LAST ys) := by
  induction xs generalizing ys with
  | nil => simp [NULL] at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons b ys =>
      rw [LIST_REL] at h
      cases xs <;> cases ys
      · exact ⟨by simp [NULL], hr a b h.1 hx.2⟩
      · simp [LIST_REL] at h
      · simp [LIST_REL] at h
      · exact ⟨by simp [NULL], (ih _ h.2 ⟨by simp [NULL], hx.2⟩).2⟩

theorem ends_code (R : line → line → Prop) (S : List sec → List sec → Prop)
    (hr : ∀ a b, R a b → is_Label a → is_Label b)
    (hn : ∀ xs, S [] xs → xs = [])
    (hc : ∀ k ls md ss ys, S (Section k ls md :: ss) ys →
      ∃ l ts m us, ys = Section l ts m :: us ∧ S ss us ∧ LIST_REL R ls ts)
    (xs ys : List sec) (h : S xs ys) (hx : EVERY sec_ends_with_label xs) :
    EVERY sec_ends_with_label ys := by
  induction xs generalizing ys with
  | nil => simp [hn _ h, EVERY]
  | cons s ss ih =>
    obtain ⟨k, ls, md⟩ := s
    obtain ⟨_, _, _, _, rfl, ht, hl⟩ := hc _ _ _ _ _ h
    rw [EVERY] at hx ⊢
    exact ⟨ends_lines R hr _ _ hl hx.1, ih _ ht hx.2⟩

theorem union_cons {α β : Type} (f : α → β → Prop) (a : α) (xs : List α) (x : β) :
    BIGUNION (IMAGE f (LIST_TO_SET (a :: xs))) x ↔
      f a x ∨ BIGUNION (IMAGE f (LIST_TO_SET xs)) x := by
  constructor
  · rintro ⟨_, ⟨y, rfl, hy⟩, h⟩
    rcases List.mem_cons.mp hy with rfl | ht
    · exact .inl h
    exact .inr ⟨_, ⟨_, rfl, ht⟩, h⟩
  · rintro (h | ⟨_, ⟨y, rfl, hy⟩, h⟩)
    · exact ⟨_, ⟨a, rfl, List.mem_cons_self⟩, h⟩
    exact ⟨_, ⟨y, rfl, List.mem_cons_of_mem _ hy⟩, h⟩

theorem sum_reverse (f : line → Nat) (xs : List line) :
    SUM (MAP f (REVERSE xs)) = SUM (MAP f xs) := by
  simp only [MAP, REVERSE, List.map_reverse]
  exact Aux.SUM_perm (List.reverse_perm _)

theorem fresh_extract (k j : Nat) (xs : List line) (h : EVERY (sec_label_ok k) xs)
    (hf : (k,j) ∉ extract_labels xs) : ¬MEM j (MAP Prod.snd (extract_labels xs)) := by
  induction xs with
  | nil => simp [extract_labels, MEM, MAP]
  | cons a xs ih =>
    cases a <;> simp only [extract_labels, EVERY, sec_label_ok, List.mem_cons,
      MEM, MAP, List.map_cons, Prod.mk.injEq] at *
    · obtain ⟨⟨rfl, _⟩, ht⟩ := h
      exact fun hm => hf (hm.imp (fun e => ⟨rfl, e⟩) (fun t => by
        apply Classical.byContradiction
        intro hn
        exact ih ht hn t))
    · exact ih h.2 hf
    · exact ih h.2 hf

end Aux.M17PartG
