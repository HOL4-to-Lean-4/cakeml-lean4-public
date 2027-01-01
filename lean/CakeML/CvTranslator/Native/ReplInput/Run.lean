import CakeML.CvTranslator.Native.Repl.Code
import CakeML.CvTranslator.Native.Repl.Inj
/-! A run of the type inferencer in the verified evaluator proves HOL4's equation about it: from a state `st` and a program `prog` to the new state `st'`. -/
namespace CvNative.ReplInput
open HOL basis_cv source_cv unify_cv infer_cv infer CvNative.ReplRun

/-- the run `r` gave an answer, and it is `v` -/
def gives (r : Option V) (v : V) : Bool := match r with | some x => V.beq x v | none => false

/-- the evaluator, started on the state `c` and the program `p`, answers "success" with the state `r` -/
def run (c p r : V) : Bool := gives (eval CvNative.ReplRun.code (2 ^ 60) [c, p] mainE) (.pair (.num 0) r)

theorem of_run {c p r : V} {st st' : inf_env × Nat} {prog : List ast.dec}
    (hc : c.den = from_pair from_infer_infer_inf_env cv.Num st) (hp : p.den = from_list from_ast_ast_dec prog)
    (hr' : r.den = from_pair from_infer_infer_inf_env cv.Num st') (h : run c p r = true) :
    infertype_prog_inc st prog = ml_monadBase.exc.M_success st' := by
  unfold run gives at h
  split at h
  case h_2 => simp at h
  rename_i x hr
  rw [beq_iff] at h
  subst h
  have e := (eval_sound CvNative.ReplRun.code F code_ok (2 ^ 60)).1 _ _ _ hr
  simp only [List.map_cons, List.map_nil, mainE_den, hc, hp, V.den, hr'] at e
  rw [← cv_infertype_prog_inc_thm] at e
  exact success_inj (pair_inj env_inj (fun _ _ h => cv.Num.inj h)) e
end CvNative.ReplInput
