-- Translation of CakeML `translator/other-examples/auxiliary/ninetyOneScript.sml` (milestone 7).
import CakeML.Prelude.Recursion
import CakeML.Aux.M3PartA.Unification

noncomputable section
open Classical
namespace ninetyOne
open HOL

/- HOL4: ∀R. N_aux R = WFREC R (λN a. I (if a > 100 then a − 10 else N (N (a + 11)))) -/
def N_aux (R : Nat → Nat → Prop) : Nat → Nat :=
  WFREC R (fun N a => if a > 100 then a - 10 else N (N (a + 11)))

/-- The recursion of `N` together with the value equation that its nested call needs for termination. -/
def Aux.N_value (x : Nat) : { y : Nat // y = if x > 100 then x - 10 else 91 } :=
  if h : x > 100 then ⟨x - 10, by simp [h]⟩
  else
    match Aux.N_value (x + 11) with
    | ⟨r, hr⟩ =>
      match Aux.N_value r with
      | ⟨s, hs⟩ => ⟨s, by rw [if_neg h]; split at hr <;> split at hs <;> omega⟩
termination_by 101 - x
decreasing_by
  · omega
  · split at hr <;> omega
/- HOL4: N x = if x > 100 then x − 10 else N (N (x + 11)) -/
def N (x : Nat) : Nat := (Aux.N_value x).1

section SpecificationTheorems
set_option autoImplicit false

/- HOL4: WF R /\
  (!x. ~(x > 100) ==> R (N_aux R (x + 11)) x) /\
  (!x. ~(x > 100) ==> R (x + 11) x)
    ==>
  !n. N(n) = if n>100 then n-10 else 91 -/
theorem Npartly_correct (R : Nat → Nat → Prop) :
    WF R ∧ (∀ x, ¬ x > 100 → R (N_aux R (x + 11)) x) ∧ (∀ x, ¬ x > 100 → R (x + 11) x) →
    ∀ n, N n = if n > 100 then n - 10 else 91 := by
  exact fun _ n => (Aux.N_value n).2

/- HOL4: WF R /\
  (!x. ~(x > 100) ==> R (N_aux R (x + 11)) x) /\
  (!x. ~(x > 100) ==> R (x + 11) x)
    ==>
  !n. N_aux R n = if n>100 then n-10 else 91 -/
theorem N_aux_partial_correctness (R : Nat → Nat → Prop) :
    WF R ∧ (∀ x, ¬ x > 100 → R (N_aux R (x + 11)) x) ∧ (∀ x, ¬ x > 100 → R (x + 11) x) →
    ∀ n, N_aux R n = if n > 100 then n - 10 else 91 := by
  rintro ⟨wf, inner, outer⟩ n
  induction n using (_root_.Aux.M3PartA.wellFounded_of_WF wf).induction with
  | h n ih =>
    have eq : N_aux R n = if n > 100 then n - 10 else
        RESTRICT (N_aux R) R n (RESTRICT (N_aux R) R n (n + 11)) :=
      _root_.Aux.M3PartA.wfrec_eq wf (fun f x => if x > 100 then x - 10 else f (f (x + 11))) n
    rw [eq]
    by_cases e : n > 100
    · simp [e]
    rw [if_neg e, if_neg e, RESTRICT, RESTRICT, if_pos (outer _ e), if_pos (inner _ e),
      ih _ (inner _ e), ih _ (outer _ e)]
    grind

/- HOL4: (\x' x''. 101 < x' + (101 - x'') /\ x'' < 101) = measure \x. 101-x -/
theorem unexpand_measure :
    (fun x' x'' : Nat => 101 < x' + (101 - x'') ∧ x'' < 101) = HOL.measure (fun x : Nat => 101 - x) := by
  funext x y
  apply propext
  change _ ↔ 101 - x < 101 - y
  omega

/- HOL4: N x = if x > 100 then x − 10 else N (N (x + 11)) -/
theorem N_def (x : Nat) : N x = if x > 100 then x - 10 else N (N (x + 11)) := by
  have val : ∀ y, N y = if y > 100 then y - 10 else 91 := fun y => (Aux.N_value y).2
  rw [val x, val (x + 11), val]
  grind

/- HOL4: ∀P. (∀x. (¬(x > 100) ⇒ P (N (x + 11))) ∧ (¬(x > 100) ⇒ P (x + 11)) ⇒ P x) ⇒ ∀v. P v -/
theorem N_ind : ∀ P : Nat → Prop,
    (∀ x, (¬ x > 100 → P (N (x + 11))) ∧ (¬ x > 100 → P (x + 11)) → P x) → ∀ v, P v := by
  intro P step v
  suffices ∀ k : Nat, ∀ x, 101 - x ≤ k → P x from this _ _ (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    apply step
    constructor
    · intro le
      have val : N (x + 11) = if x + 11 > 100 then x + 11 - 10 else 91 := (Aux.N_value _).2
      apply ih (101 - N (x + 11)) _ _ (Nat.le_refl _)
      split at val <;> omega
    · intro le
      exact ih (101 - (x + 11)) (by omega) _ (Nat.le_refl _)

/- HOL4: !x. N x = if x > 100 then x - 10 else 91 -/
theorem N_correct : ∀ x, N x = if x > 100 then x - 10 else 91 := by
  exact fun x => (Aux.N_value x).2

end SpecificationTheorems

end ninetyOne

