-- Translation of CakeML `translator/okasaki-examples/okasaki_miscScript.sml` (milestone 7).
import CakeML.Prelude.BagExtra
import CakeML.Prelude.List

noncomputable section
open Classical
namespace okasaki_misc
open HOL
variable {α : Type}

/- HOL4: list_to_bag [] = {||} ∧ ∀h t. list_to_bag (h::t) = BAG_INSERT h (list_to_bag t) -/
def list_to_bag : List α → bag α
  | [] => EMPTY_BAG
  | h :: t => BAG_INSERT h (list_to_bag t)

/- HOL4: !leq x y. WeakLinearOrder leq ⇒ (~leq x y <=> leq y x ∧ x ≠ y) -/
theorem WeakLinearOrder_neg : ∀ (leq : α → α → Prop) (x y : α),
    WeakLinearOrder leq → (¬ leq x y ↔ leq y x ∧ x ≠ y) := by
  rintro R x y ⟨⟨reflR, anti, _⟩, tri⟩
  constructor
  · intro h
    have ne : x ≠ y := by rintro rfl; exact h (reflR x)
    exact ⟨((tri x y).resolve_left h).resolve_right ne, ne⟩
  · exact fun ⟨hy, ne⟩ hx => ne (anti _ _ hx hy)

/- HOL4: !P b1 b2. BAG_EVERY P b1 ⇒ BAG_EVERY P (BAG_DIFF b1 b2) -/
theorem BAG_EVERY_DIFF : ∀ (P : α → Prop) (b1 b2 : bag α),
    BAG_EVERY P b1 → BAG_EVERY P (BAG_DIFF b1 b2) := by
  intro P b c h x hx
  apply h
  simp only [BAG_IN, BAG_DIFF] at *
  omega

/- HOL4: !P x. BAG_EVERY P (EL_BAG x) = P x -/
theorem BAG_EVERY_EL : ∀ (P : α → Prop) (x : α), BAG_EVERY P (EL_BAG x) ↔ P x := by
  intro P x
  constructor
  · exact fun h => h x (by simp [BAG_IN, EL_BAG, BAG_INSERT, EMPTY_BAG])
  · intro h y hy
    by_cases e : y = x
    · exact e.symm ▸ h
    · simp [BAG_IN, EL_BAG, BAG_INSERT, EMPTY_BAG, e] at hy

/- HOL4: !x m b1 b2.
  BAG_INN x m (BAG_DIFF b1 b2) =
  ∃n1 n2. (m = n1 - n2) ∧
          BAG_INN x n1 b1 ∧ BAG_INN x n2 b2 ∧ ~BAG_INN x (n2 + 1) b2 -/
theorem BAG_INN_BAG_DIFF : ∀ (x : α) (m : Nat) (b1 b2 : bag α),
    BAG_INN x m (BAG_DIFF b1 b2) ↔
      ∃ n1 n2 : Nat, m = n1 - n2 ∧ BAG_INN x n1 b1 ∧ BAG_INN x n2 b2 ∧ ¬ BAG_INN x (n2 + 1) b2 := by
  intro x m b c
  simp only [BAG_INN, BAG_DIFF]
  constructor
  · intro h
    by_cases hm : m = 0
    · exact ⟨0, c x, by omega, by omega, by omega, by omega⟩
    · exact ⟨m + c x, c x, by omega, by omega, by omega, by omega⟩
  · rintro ⟨a, d, _, _, _, _⟩
    omega

/- HOL4: !x b. BAG_DIFF (BAG_INSERT x b) (EL_BAG x) = b -/
theorem BAG_DIFF_INSERT2 : ∀ (x : α) (b : bag α), BAG_DIFF (BAG_INSERT x b) (EL_BAG x) = b := by
  intro x b
  funext y
  by_cases h : y = x <;> simp [BAG_DIFF, EL_BAG, BAG_INSERT, EMPTY_BAG, h]

/- HOL4: ∀P l. list_to_bag (FILTER P l) = BAG_FILTER P (list_to_bag l) -/
theorem list_to_bag_filter : ∀ (P : α → Prop) (l : List α),
    list_to_bag (FILTER P l) = BAG_FILTER P (list_to_bag l) := by
  intro P l
  induction l with
  | nil => funext x; simp [FILTER, list_to_bag, BAG_FILTER, EMPTY_BAG]
  | cons a l ih =>
    funext x
    by_cases ha : P a <;> by_cases h : x = a <;>
      simp [FILTER, ha, list_to_bag, ih, BAG_FILTER, BAG_INSERT, h]

/- HOL4: ∀l1 l2. list_to_bag (l1 ++ l2) = BAG_UNION (list_to_bag l1) (list_to_bag l2) -/
theorem list_to_bag_append : ∀ l1 l2 : List α,
    list_to_bag (l1 ++ l2) = BAG_UNION (list_to_bag l1) (list_to_bag l2) := by
  intro l r
  induction l with
  | nil => funext x; simp [list_to_bag, EMPTY_BAG, BAG_UNION]
  | cons a l ih =>
    funext x
    by_cases h : x = a <;>
      simp [list_to_bag, ih, BAG_UNION, BAG_INSERT, h, Nat.add_right_comm]

/- HOL4: !l1 l2. PERM l1 l2 ⇒ (list_to_bag l1 = list_to_bag l2) -/
theorem list_to_bag_to_perm : ∀ l1 l2 : List α, PERM l1 l2 → list_to_bag l1 = list_to_bag l2 := by
  intro l r h
  funext x
  have e := congrFun (congrArg list_to_bag (h x)) x
  simpa [list_to_bag_filter, BAG_FILTER] using e

/- HOL4: !l1 l2 x.
  (list_to_bag (FILTER ($= x) l1) = list_to_bag (FILTER ($= x) l2))
  ⇒
  (FILTER ($= x) l1 = FILTER ($= x) l2) -/
theorem perm_to_list_to_bag_lem : ∀ (l1 l2 : List α) (x : α),
    list_to_bag (FILTER (fun y => x = y) l1) = list_to_bag (FILTER (fun y => x = y) l2) →
      FILTER (fun y => x = y) l1 = FILTER (fun y => x = y) l2 := by
  intro l r x h
  have eq : ∀ s : List α, FILTER (fun y => x = y) s =
      List.replicate (list_to_bag (FILTER (fun y => x = y) s) x) x := by
    intro s
    induction s with
    | nil => rfl
    | cons y s ih =>
      by_cases e : x = y
      · subst y
        simp only [FILTER, if_true, list_to_bag, BAG_INSERT, List.replicate_succ]
        exact congrArg (List.cons x) ih
      · simpa only [FILTER, if_neg e] using ih
  rw [eq l, h, ← eq r]

/- HOL4: !l1 l2. (list_to_bag l1 = list_to_bag l2) ⇒ PERM l1 l2 -/
theorem perm_to_list_to_bag : ∀ l1 l2 : List α, list_to_bag l1 = list_to_bag l2 → PERM l1 l2 := by
  intro l r h x
  apply perm_to_list_to_bag_lem
  rw [list_to_bag_filter, list_to_bag_filter, h]

/- HOL4: !l1 l2. (list_to_bag l1 = list_to_bag l2) = PERM l1 l2 -/
theorem list_to_bag_perm : ∀ l1 l2 : List α, list_to_bag l1 = list_to_bag l2 ↔ PERM l1 l2 := by
  exact fun l r => ⟨perm_to_list_to_bag l r, list_to_bag_to_perm l r⟩

/- HOL4: !R l. transitive R ∧ SORTED R l ⇒ SORTED (\x y. R y x) (REVERSE l) -/
theorem sorted_reverse_lem : ∀ (R : α → α → Prop) (l : List α),
    transitive R ∧ SORTED R l → SORTED (fun x y => R y x) (REVERSE l) := by
  intro R l
  let S := fun x y => R y x
  have last : ∀ (xs : List α) (x y : α), SORTED S (xs ++ [x]) → S x y →
      SORTED S (xs ++ [x, y]) := by
    intro xs
    induction xs with
    | nil => simp [SORTED]
    | cons a xs ih =>
      cases xs with
      | nil => simp [SORTED]; grind
      | cons b xs =>
        intro x y h e
        exact ⟨h.1, ih x y h.2 e⟩
  induction l with
  | nil => simp [REVERSE, SORTED]
  | cons x xs ih =>
    cases xs with
    | nil => simp [REVERSE, SORTED]
    | cons y ys =>
      rintro ⟨tr, h⟩
      simpa [REVERSE, S] using last ys.reverse y x
        (by simpa [S, REVERSE] using ih ⟨tr, h.2⟩) h.1

/- HOL4: !R l. transitive R ⇒ (SORTED R (REVERSE l) = SORTED (\x y. R y x) l) -/
theorem sorted_reverse : ∀ (R : α → α → Prop) (l : List α),
    transitive R → (SORTED R (REVERSE l) ↔ SORTED (fun x y => R y x) l) := by
  intro R l tr
  constructor
  · intro h
    simpa [REVERSE] using sorted_reverse_lem R (REVERSE l) ⟨tr, h⟩
  · exact fun h => sorted_reverse_lem (fun x y => R y x) l
      ⟨fun _ _ _ h1 h2 => tr _ _ _ h2 h1, h⟩

end okasaki_misc

