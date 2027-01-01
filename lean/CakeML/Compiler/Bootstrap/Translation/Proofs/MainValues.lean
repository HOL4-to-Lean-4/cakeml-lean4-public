import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Decls.Prove
/-!
Three values of `compiler_mainProg` satisfy their specification. The release defines such a value as "some value with this property",
so it is enough to compute one: `value_fact` runs the declaration of the program, as `value_decl` of milestone 22 does, and keeps the property.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
open Lean Meta Elab Command Tactic
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate ml_translator
open Aux.CodeProof
open Aux.CodeProof.Tac

namespace M22P
/-- `value_fact x_v env d`: the goal is the specification of `x_v`; `d` is the declaration `val x = e`, which is evaluated in `env` -/
elab "value_fact " x:ident envT:term:max dT:term:max : tactic => do
  let g ← getMainGoal
  g.withContext do
    let c ← realizeGlobalConstNoOverload x
    let env ← instantiateMVars (← Tactic.elabTerm envT none)
    let d ← whnf (← instantiateMVars (← Tactic.elabTerm dT none))
    let e := d.appArg!
    let spec := Expr.const (c ++ `spec) []
    let ((w, _), _) ← (evalX env e).run {}
    let some sp ← unfoldDefinition? (mkApp spec w) | throwError "spec"
    let known (t : Expr) : MetaM (Expr × Expr) := do
      if let some ci := (← getEnv).find? ``_root_.repl_init_types.Short.repl_init_types_eq then
        let some (_, lhs, rhs) := ci.type.eq? | throwError "eq"
        let abs ← kabstract t lhs
        if abs.hasLooseBVars then
          let eqp ← mkCongrArg (.lam `y (← inferType lhs) abs .default) (.const ci.name [])
          return (abs.instantiate1 rhs, ← mkExpectedTypeHint eqp (← mkEq t (abs.instantiate1 rhs)))
      return (t, ← mkEqRefl t)
    let (sp', eq1) ← known sp.headBeta
    let m ← mkFreshExprSyntheticOpaqueMVar sp'
    solve m.mvarId! 0
    let pw ← mkExpectedTypeHint (← mkEqMPR eq1 (← instantiateMVars m)) (mkApp spec w)
    let hex ← mkAppM ``Exists.intro #[w, pw]
    let hv := mkApp (← mkAppM ``Subtype.property #[Expr.const (c ++ `witness) []]) hex
    g.assign hv
    replaceMainGoal []
end M22P

noncomputable section
namespace compiler_mainProg
open AstProg inferProg printingProg std_prelude

/- HOL4: LIST_TYPE DEC_TYPE report_exn_dec compiler_mainprog_report_exn_dec_v -/
theorem compiler_mainprog_report_exn_dec_v_thm : LIST_TYPE DEC_TYPE report_exn_dec compiler_mainprog_report_exn_dec_v := by
  value_fact compiler_mainProg.compiler_mainprog_report_exn_dec_v (merge_env compiler_mainProg.compiler_mainProg_env_9 init_env) Aux.M22Programs.dec_9607

/- HOL4: LIST_TYPE DEC_TYPE report_error_dec compiler_mainprog_report_error_dec_v -/
theorem compiler_mainprog_report_error_dec_v_thm : LIST_TYPE DEC_TYPE report_error_dec compiler_mainprog_report_error_dec_v := by
  value_fact compiler_mainProg.compiler_mainprog_report_error_dec_v (merge_env compiler_mainProg.compiler_mainProg_env_11 init_env) Aux.M22Programs.dec_9609

/- HOL4: PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) repl_init_types repl_init_types_repl_init_types_v -/
theorem repl_init_types_repl_init_types_v_thm :
    PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) repl_init_types.repl_init_types
      repl_init_types_repl_init_types_v := by
  value_fact compiler_mainProg.repl_init_types_repl_init_types_v (merge_env compiler_mainProg.compiler_mainProg_env_16 init_env) Aux.M22Programs.dec_9987

end compiler_mainProg
