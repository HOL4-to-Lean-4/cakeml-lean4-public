import CakeML.CvTranslator.Native.Repl.Code
import CakeML.CvTranslator.Native.Repl.Data
import CakeML.CvTranslator.Native.Repl.Inj

/-! The five theorems of `repl_init_types`. Only `run_repl_prog` uses Lean's compiled evaluation. -/
set_option maxRecDepth 100000

namespace CvNative.ReplRun
open HOL basis_cv source_cv unify_cv infer_cv infer
open repl_init_types (repl_prog_types)
open repl_moduleProg (repl_prog)

/-- the run `r` gave an answer, and it is `v` -/
def gives (r : Option V) (v : V) : Bool := match r with | some x => V.beq x v | none => false

/-- The only statement that Lean's compiled evaluation proves: the evaluator run on `init_config` and `repl_prog` answers "success" with `repl_prog_types`. -/
theorem run_repl_prog : gives (eval CvNative.ReplRun.code (2 ^ 60) [cfgV, progV] mainE) (.pair (.num 0) tyV) = true := by native_decide

/-- a run on a state `c` and a program `p` that answers "success" with `repl_prog_types` proves HOL4's equation -/
theorem of_run {c p : V} {st : inf_env × Nat} {prog : List ast.dec}
    (hc : c.den = from_pair from_infer_infer_inf_env cv.Num st) (hp : p.den = from_list from_ast_ast_dec prog)
    (h : gives (eval CvNative.ReplRun.code (2 ^ 60) [c, p] mainE) (.pair (.num 0) tyV) = true) :
    infertype_prog_inc st prog = ml_monadBase.exc.M_success repl_prog_types := by
  unfold gives at h
  split at h
  case h_2 => simp at h
  rename_i x hr
  rw [beq_iff] at h
  subst h
  have e := (eval_sound CvNative.ReplRun.code F code_ok (2 ^ 60)).1 _ _ _ hr
  simp only [List.map_cons, List.map_nil, mainE_den, hc, hp, V.den, tyV_ok] at e
  rw [← cv_infertype_prog_inc_thm] at e
  exact success_inj (pair_inj env_inj (fun _ _ h => cv.Num.inj h)) e

theorem repl_prog_types_thm : infertype_prog_inc (init_config, start_type_id) repl_prog = ml_monadBase.exc.M_success repl_prog_types :=
  of_run cfgV_ok progV_ok run_repl_prog

theorem run_args : gives (eval CvNative.ReplRun.code (2 ^ 60) [tyV, argsV] mainE) (.pair (.num 0) tyV) = true := by decide +kernel
theorem run_chars : gives (eval CvNative.ReplRun.code (2 ^ 60) [tyV, charsV] mainE) (.pair (.num 0) tyV) = true := by decide +kernel

theorem CommandLine_arguments_lemma : infertype_prog_inc repl_prog_types argsDec = ml_monadBase.exc.M_success repl_prog_types :=
  of_run tyV_ok argsV_ok run_args
theorem infertype_prog_inc_CommandLine_arguments : infertype_prog_inc repl_prog_types argsDec = ml_monadBase.exc.M_success repl_prog_types :=
  CommandLine_arguments_lemma
theorem Repl_charsFrom_lemma : infertype_prog_inc repl_prog_types charsDec = ml_monadBase.exc.M_success repl_prog_types :=
  of_run tyV_ok charsV_ok run_chars
theorem infertype_prog_inc_Repl_charsFrom : infertype_prog_inc repl_prog_types charsDec = ml_monadBase.exc.M_success repl_prog_types :=
  Repl_charsFrom_lemma

end CvNative.ReplRun

