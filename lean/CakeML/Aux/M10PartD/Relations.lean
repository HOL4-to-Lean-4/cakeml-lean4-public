import CakeML.Prelude.List

namespace Aux.M10PartD
open HOL

theorem list_rel_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => exact h.elim
    | cons y ys => exact congrArg Nat.succ (ih h.2)

theorem list_rel_append {α β : Type} {R : α → β → Prop}
    {xs zs : List α} {ys ws : List β} (h : LIST_REL R xs ys) (h' : LIST_REL R zs ws) :
    LIST_REL R (xs ++ zs) (ys ++ ws) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => exact h.elim
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem list_rel_reverse {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : LIST_REL R xs ys) :
    LIST_REL R xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => exact h.elim
    | cons y ys =>
      simpa only [List.reverse_cons] using
        list_rel_append (ih h.2) (show LIST_REL R [x] [y] from ⟨h.1, trivial⟩)

theorem list_rel_take {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : LIST_REL R xs ys) (n : Nat) :
    LIST_REL R (xs.take n) (ys.take n) := by
  induction n generalizing xs ys with
  | zero => trivial
  | succ n ih =>
    cases xs <;> cases ys <;> simp_all [LIST_REL, List.take_succ_cons]

theorem list_rel_drop {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : LIST_REL R xs ys) (n : Nat) :
    LIST_REL R (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => exact h
  | succ n ih =>
    cases xs <;> cases ys <;> simp_all [LIST_REL, List.drop_succ_cons]

theorem list_rel_el {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : LIST_REL R xs ys) (n : Nat) (hn : n < xs.length) :
    R (EL n xs) (EL n ys) := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [LIST_REL, EL, HD]
  | succ n ih =>
    cases xs <;> cases ys <;> simp_all [LIST_REL, EL, TL]

theorem list_rel_genlist {α β : Type} {R : α → β → Prop}
    (f : Nat → α) (g : Nat → β) (n : Nat) (h : ∀ i, i < n → R (f i) (g i)) :
    LIST_REL R (GENLIST f n) (GENLIST g n) := by
  have app (xs : List α) (ys : List β) (a : α) (b : β)
      (hr : LIST_REL R xs ys) (hab : R a b) : LIST_REL R (SNOC a xs) (SNOC b ys) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL, SNOC]
    | cons x xs ih => cases ys <;> simp_all [LIST_REL, SNOC]
  induction n with
  | zero => trivial
  | succ n ih =>
    exact app _ _ _ _ (ih (fun i hi => h i (by omega))) (h n (by omega))

end Aux.M10PartD
