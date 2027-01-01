import CakeML.CvTranslator.Native.ReplInput.StateLib
import CakeML.CvTranslator.Native.ReplInput.Basis
import CakeML.CvTranslator.Native.ReplInput.TypesBefore
import CakeML.CvTranslator.Native.ReplInput.TypesAst
import CakeML.CvTranslator.Native.ReplInput.TypesModule
import CakeML.CvTranslator.Native.ReplInput.TypesFinal
/-!
`input_ast_pp_inference_thm`: the inferencer on `ast_pp_decs`, with the state in which it ends. This module imports the other data, because values that two modules make
independently have the same names.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv unify_cv infer_cv infer infer_t repl_inputMetadata CvNative.ReplRun sptree

open Lean Meta Elab Command in
/-- the entries of a map that is written as updates of the empty map -/
elab "map_entries " n:ident " := " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let some (.defnInfo d) := (← getEnv).find? (← instantiateMVars e).getAppFn.constName! | throwError "definition"
  let mut m := d.value.getAppArgs[1]!; let mut l := #[]
  while m.isAppOf ``HOL.FUPDATE do
    l := l.push m.appArg!; m := m.appFn!.appArg!
  let ty ← inferType l[0]!
  addDecl (.defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := mkApp (.const ``List [0]) ty, value := ← mkListLit ty l.toList, hints := .abbrev, safety := .safe })
open Lean Meta Elab Tactic in
/-- both sides compute to the same; only the kernel looks -/
elab "kernel_refl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "equation"
  g.assign (← mkEqRefl a)
map_entries ppL := input_ast_pp_infer_state
theorem ppL_ok : input_ast_pp_infer_state = ⟨165, ofL ppL, 53⟩ := by kernel_refl
cv_quote ppTree := from_sptree_sptree_spt from_infer_t_infer_t_infer_t (treeL ppL)
cv_quote ppP := from_list from_ast_ast_dec AstProg.ast_pp_decs
cv_quote ppI := from_infer_infer_inf_env input_ast_pp_ienv

def fstV : V → V | .pair a _ => a | _ => .num 0
theorem fstV_ok (v : V) : (fstV v).den = cv_fst v.den := by cases v <;> rfl
def stV : V := .pair (.num 165) (.pair ppTree (.num 53))
theorem stV_ok : stV.den = from_infer_infer_infer_st input_ast_pp_infer_state := by
  rw [ppL_ok]
  show cv.Pair (.Num 165) (.Pair ppTree.den (.Num 53)) = _
  rw [ppTree_ok, from_infer_infer_infer_st, from_fmap_eq, treeL_eq ppL (by decide +kernel)]

theorem run_pp : runCall (fstV astT) ppP 53 ppI stV = true := by native_decide
theorem env_ok : (fstV astT).den = from_infer_infer_inf_env (Prod.fst repl_input_ast_types) := by rw [fstV_ok, astT_ok]; rfl
theorem pp_inference : infer_ds (Prod.fst repl_input_ast_types) AstProg.ast_pp_decs { next_uvar := 0, subst := FEMPTY, next_id := 53 : infer_st } =
    (ml_monadBase.exc.M_success input_ast_pp_ienv, input_ast_pp_infer_state) := of_call env_ok ppP_ok ppI_ok stV_ok run_pp
end CvNative.ReplInput
