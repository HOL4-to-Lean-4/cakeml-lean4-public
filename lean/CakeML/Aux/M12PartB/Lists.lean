import CakeML.Compiler.Backend.RegAlloc.LinearScan

open Classical
noncomputable section
namespace Aux.M12PartB
open HOL

theorem length_update {α : Type} (x : α) : ∀ n (l : List α),
    LENGTH (LUPDATE x n l) = LENGTH l := by
  intro n l
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih => cases n <;> simp [LUPDATE, LENGTH, ih]

theorem el_update {α : Type} [Nonempty α] (x : α) : ∀ i j (l : List α),
    EL i (LUPDATE x j l) = if i = j ∧ j < LENGTH l then x else EL i l := by
  intro i j l
  induction l generalizing i j with
  | nil => cases j <;> simp [LUPDATE, LENGTH]
  | cons a l ih =>
    cases i <;> cases j <;> simp [LUPDATE, EL, HD, TL, LENGTH, ih]

theorem foldl_reverse {α β : Type} (f : α → β → β) (z : β) (l : List α) :
    FOLDL (fun b a => f a b) z l = FOLDR f z (REVERSE l) := by
  simp [FOLDL, FOLDR, REVERSE, List.foldr_reverse]

theorem nodup_reverse {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih ht, by simp, ?_⟩
    intro x hx y hy he
    have hy' : y = a := by simpa using hy
    subst y
    subst x
    exact hn (by simpa using hx)

theorem every_iff {α : Type} (P : α → Prop) (l : List α) :
    EVERY P l ↔ ∀ x, MEM x l → P x := by
  induction l with
  | nil => simp [EVERY, MEM]
  | cons a l ih => simp only [EVERY, MEM, List.mem_cons, ih]; exact ⟨
      fun h x hx => hx.elim (fun hx => hx ▸ h.1) (h.2 x),
      fun h => ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

theorem sorted_tail {α : Type} (R : α → α → Prop) (x : α) (l : List α)
    (h : SORTED R (x :: l)) : SORTED R l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2

theorem sorted_head_le (x : Int × Nat) (l : List (Int × Nat))
    (h : SORTED (fun a b => a.1 ≤ b.1) (x :: l)) :
    ∀ y, MEM y (x :: l) → x.1 ≤ y.1 := by
  induction l generalizing x with
  | nil => intro y hy; have := List.mem_singleton.1 hy; subst y; exact Int.le_refl _
  | cons z l ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Int.le_refl _
    · exact Int.le_trans h.1 (ih z h.2 y hy)

theorem distinct_move {α : Type} (a : α) (xs ys : List α)
    (h : (xs ++ a :: ys).Nodup) : (a :: (xs ++ ys)).Nodup := by
  rw [List.nodup_append, List.nodup_cons] at h
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, h.1, h.2.1.2, ?_⟩
  · intro ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h.2.2 a ha a (by simp) rfl
    · exact h.2.1.1 ha
  · intro x hx y hy
    exact h.2.2 x hx y (List.mem_cons_of_mem a hy)

end Aux.M12PartB
