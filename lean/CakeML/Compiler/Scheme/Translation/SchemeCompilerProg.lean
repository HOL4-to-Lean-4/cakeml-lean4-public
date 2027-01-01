import CakeML.Prelude.M23Library

/- The rest of scheme_compilerProgScript.sml is a call of HOL4's translator; its program is in FrontEndPrograms. -/
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace scheme_compilerProg
open HOL

/- HOL4: list_to_set_ind (:α) ⇔
  ∀P. (∀v3 v4. (∀x2_v2_ x1_v1_. v3 = x2_v2_::x1_v1_ ⇒ v4 ≠ x2_v2_ ⇒ P x1_v1_ v4) ⇒ P v3 v4) ⇒ ∀v3 v4. P v3 v4 -/
def list_to_set_ind (α : Type) : Prop :=
  ∀ (P : List α → α → Prop),
    (∀ (v3 : List α) (v4 : α),
        (∀ (x2_v2_ : α) (x1_v1_ : List α), v3 = x2_v2_ :: x1_v1_ → ¬v4 = x2_v2_ → P x1_v1_ v4) → P v3 v4) →
      ∀ (v3 : List α) (v4 : α), P v3 v4

/- HOL4: list_to_set_ind (:α) -/
theorem list_to_set_ind_thm {α : Type} : list_to_set_ind α := by
  intro P h l
  induction l with
  | nil => intro x; exact h _ _ (by intro _ _ e; cases e)
  | cons y ys ih => intro x; exact h _ _ (by intro a b e _; cases e; exact ih x)

end scheme_compilerProg
end
