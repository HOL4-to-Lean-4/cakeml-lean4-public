import CakeML.Compiler.Backend.Semantics.BackendProps

namespace Aux.M17PartK
open HOL backendProps sptree

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem every_rel {α : Type} {R : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, R x y → P x = P y) {xs ys : List α}
    (hr : LIST_REL R xs ys) : EVERY P xs = EVERY P ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim hr
    | cons y ys =>
      rw [LIST_REL] at hr
      rw [EVERY, EVERY, h x y hr.1, ih hr.2]

theorem labels_mem {α β : Type} (f : α → set β) (xs : List α) (b : β) :
    BIGUNION (IMAGE f (LIST_TO_SET xs)) b ↔ ∃ x ∈ xs, f x b := by
  constructor
  · rintro ⟨s, ⟨x, rfl, hx⟩, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨f x, ⟨x, rfl, hx⟩, h⟩

theorem labels_cons {α β : Type} (f : α → set β) (x : α) (xs : List α) :
    BIGUNION (IMAGE f (LIST_TO_SET (x :: xs))) =
      UNION (f x) (BIGUNION (IMAGE f (LIST_TO_SET xs))) := by
  funext b
  simp [UNION, labels_mem, or_and_right, exists_or]

theorem labels_rel {α β : Type} {R : α → α → Prop} {f : α → set β}
    (h : ∀ x y, R x y → f x = f y) {xs ys : List α}
    (hr : LIST_REL R xs ys) :
    BIGUNION (IMAGE f (LIST_TO_SET xs)) = BIGUNION (IMAGE f (LIST_TO_SET ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim hr
    | cons y ys =>
      rw [LIST_REL] at hr
      rw [labels_cons, labels_cons f y, h x y hr.1, ih hr.2]

theorem every_subset {α β : Type} {P : α → Prop} {f : α → set β} {s : set β}
    (h : ∀ x, P x = SUBSET (f x) s) (xs : List α) :
    EVERY P xs = SUBSET (BIGUNION (IMAGE f (LIST_TO_SET xs))) s := by
  apply propext
  rw [every_iff]
  constructor
  · intro he b hb
    obtain ⟨x, hx, hf⟩ := (labels_mem _ _ _).mp hb
    exact (h x).mp (he x hx) b hf
  · intro hs x hx
    rw [h]
    exact fun b hb => hs b ((labels_mem _ _ _).mpr ⟨x, hx, hb⟩)

theorem image_zero (s : set (Nat × Nat)) (n : Nat) :
    IMAGE Prod.fst (restrict_zero s) n ↔ s (n, 0) := by
  constructor
  · rintro ⟨⟨i, j⟩, rfl, hi, hj⟩
    change j = 0 at hj
    subst j
    exact hi
  · intro h
    exact ⟨(n, 0), rfl, h, rfl⟩

theorem domain_insert (n : Nat) (acc : spt Unit) (k : Nat) :
    domain (sptree.insert n () acc) k ↔ k = n ∨ domain acc k := by
  rw [Aux.domain_iff, Aux.domain_iff, Aux.lookup_insert]
  by_cases h : k = n <;> simp [h]

theorem fold_zero {α : Type} {g : α → spt Unit → spt Unit} {f : α → set (Nat × Nat)}
    (h : ∀ x acc, domain (g x acc) = UNION (IMAGE Prod.fst (restrict_zero (f x))) (domain acc))
    (xs : List α) (acc : spt Unit) :
    domain (FOLDR g acc xs) =
      UNION (IMAGE Prod.fst (restrict_zero (BIGUNION (IMAGE f (LIST_TO_SET xs))))) (domain acc) := by
  induction xs with
  | nil =>
    funext n
    simp [FOLDR, UNION, image_zero, labels_mem]
  | cons x xs ih =>
    change domain (g x (FOLDR g acc xs)) = _
    rw [h, ih, labels_cons]
    funext n
    simp only [UNION, image_zero, or_assoc]

end Aux.M17PartK
