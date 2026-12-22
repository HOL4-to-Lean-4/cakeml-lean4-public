import CakeML.Prelude.Llist

namespace Aux.M3PartC
open HOL Classical

theorem lazy_cons_rep {α : Type} (x : α) (xs : llist α) (n : Nat) :
    (LCONS x xs).rep n = if n = 0 then some x else xs.rep (n-1) := by
  have ok : ∀ k, (if k = 0 then some x else xs.rep (k-1)) = none →
      (if k+1 = 0 then some x else xs.rep (k+1-1)) = none := by
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => simpa using xs.ok k (by simpa using hk)
  unfold LCONS llist_abs
  split
  · rfl
  · contradiction

theorem finite_list_roundtrip {α : Type} (xs : List α) : llist.toList (llist.fromList xs) = some xs := by
  have head (x : α) (t : llist α) : LHD (LCONS x t) = some x := by simp [LHD,llist_rep,lazy_cons_rep]
  have tail (x : α) (t : llist α) : LTL (LCONS x t) = some t := by
    simp only [LTL,head,llist_rep,lazy_cons_rep,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    cases t with
    | mk rep ok => unfold llist_abs; rw [dif_pos ok]
  have fin : LFINITE (llist.fromList xs) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons _ _ ih
  have length : llength_rel (llist.fromList xs) xs.length := by
    clear fin
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons _ _ _ ih
  have domain {t : llist α} {n} (h : llength_rel t n) : ∀ i, t.rep i = none ↔ n ≤ i := by
    induction h with
    | nil => intro i; simp [LNIL,llist_abs]
    | cons x n t _ ih => intro i; cases i <;> simp [lazy_cons_rep,ih]
  have eq : Classical.epsilon (llength_rel (llist.fromList xs)) = xs.length := by
    have selected := Classical.epsilon_spec (p := llength_rel (llist.fromList xs)) ⟨_,length⟩
    apply Nat.le_antisymm
    · exact (domain selected _).1 ((domain length _).2 (Nat.le_refl _))
    · exact (domain length _).1 ((domain selected _).2 (Nat.le_refl _))
  simp only [llist.toList,fin,if_true,LLENGTH,eq,THE]
  clear eq fin length
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,llist.fromList,LTAKE,head,tail,THE]
    rw [ih]

theorem list_prefix_lazy {α : Type} {xs ys : List α} (h : isPREFIX xs ys) :
    LPREFIX (llist.fromList xs) (llist.fromList ys) := by
  simpa only [LPREFIX,finite_list_roundtrip] using h

theorem finite_prefix_bound {α : Type} {xs ys : List α} {u : llist α} (p : isPREFIX xs ys)
    (bound : LPREFIX (llist.fromList ys) u) : LPREFIX (llist.fromList xs) u := by
  simp only [LPREFIX,finite_list_roundtrip] at bound ⊢
  cases hu : llist.toList u with
  | some zs =>
    rw [hu] at bound
    change isPREFIX ys zs at bound
    change isPREFIX xs zs
    clear hu
    induction xs generalizing ys zs with
    | nil => trivial
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases zs with
        | nil => contradiction
        | cons z zs => exact ⟨p.1.trans bound.1,ih p.2 zs bound.2⟩
  | none =>
    rw [hu] at bound
    change LTAKE ys.length u = some ys at bound
    change LTAKE xs.length u = some xs
    clear hu
    induction xs generalizing ys u with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rcases p with ⟨rfl,p⟩
        simp only [List.length_cons,LTAKE] at bound ⊢
        split at bound <;> try contradiction
        rename_i hd he
        split at bound <;> try contradiction
        rename_i tl ht
        cases bound
        rw [show LTAKE xs.length (THE (LTL u)) = some xs by exact ih p ht]

end Aux.M3PartC
