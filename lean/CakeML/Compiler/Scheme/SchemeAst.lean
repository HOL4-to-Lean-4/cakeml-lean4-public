import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_ast
open HOL
open mlstring (mlstring)

/- HOL4: (∀env' e env. env ⊆ env' ∧ static_scope env e ⇒ static_scope env' e) ∧
  ∀env' es env. env ⊆ env' ∧ static_scope_list env es ⇒ static_scope_list env' es -/
theorem static_scope_mono_all :
    (∀ (env' : mlstring → Prop) (e : exp) (env : mlstring → Prop),
        SUBSET env env' ∧ static_scope env e → static_scope env' e) ∧
      ∀ (env' : mlstring → Prop) (es : List exp) (env : mlstring → Prop),
        SUBSET env env' ∧ static_scope_list env es → static_scope_list env' es := by
  refine (static_scope.mutual_induct
    (fun env e => ∀ env', SUBSET env env' ∧ static_scope env e → static_scope env' e)
    (fun env es => ∀ env', SUBSET env env' ∧ static_scope_list env es → static_scope_list env' es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).imp (fun h env' e env => h env e env') (fun h env' es env => h env es env')
  all_goals
    intros
    simp only [static_scope, static_scope_list, SUBSET] at *
    grind [UNION]

/- HOL4: ∀env' e env. env ⊆ env' ∧ static_scope env e ⇒ static_scope env' e -/
theorem static_scope_mono (env' : mlstring → Prop) (e : exp) (env : mlstring → Prop) :
    SUBSET env env' ∧ static_scope env e → static_scope env' e := by
  exact static_scope_mono_all.1 env' e env

/- HOL4: ∀env. static_scope_list env = EVERY (static_scope env) -/
theorem every_static_scope (env : mlstring → Prop) : static_scope_list env = EVERY (static_scope env) := by
  funext es
  induction es with
  | nil => simp [static_scope_list, EVERY]
  | cons e es ih => simp [static_scope_list, EVERY, ih]

end scheme_ast
