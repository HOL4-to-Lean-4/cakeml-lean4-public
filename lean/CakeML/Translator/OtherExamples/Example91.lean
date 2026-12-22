-- Translation of CakeML `translator/other-examples/example_91Script.sml` (milestone 7).
import CakeML.Translator.OtherExamples.Auxiliary.NinetyOne
import CakeML.Translator.StdPrelude

noncomputable section
open Classical
namespace example_91
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192

/- HOL4: n_v =
  Recclosure (merge_env empty_env init_env)
    [(«n»,«v1»,
      If (App (Test (Compare Gt) IntT) [Var (Short «v1»); Lit (IntLit 100)])
        (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 10)])
        (App Opapp
           [Var (Short «n»); App Opapp [Var (Short «n»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 11)]]]))]
    «n» -/
def n_v : v :=
  Recclosure (merge_env empty_env init_env) [((mlit "n"), (mlit "v1"), ast.If (ast.App (ast.Test (ast.Compare ast.Gt) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 100)]) (ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 10)]) (ast.App ast.Opapp [ast.Var (Short (mlit "n")), ast.App ast.Opapp [ast.Var (Short (mlit "n")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 11)]]]))] (mlit "n")
/- HOL4: example_91_env = write «n» n_v empty_env -/
def example_91_env : sem_env v :=
  write (mlit "n") n_v empty_env

/- HOL4: (NUM ⟶ NUM) N n_v -/
theorem n_v_thm : Arrow NUM NUM ninetyOne.N n_v := by
  have recStep : ∀ (env : sem_env v) (fn arg : mlstring) body (n : Nat),
      (∀ u, NUM n u → ml_translator.Eval
        (write arg u (write fn (Recclosure env [(fn,arg,body)] fn) env)) body
        (NUM (ninetyOne.N n))) →
      AppReturns (NUM n) (Recclosure env [(fn,arg,body)] fn) (NUM (ninetyOne.N n)) := by
    intro env fn arg body n h u hu rs po
    obtain ⟨w,m,p,hw,hv⟩ := h u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have value : ∀ n, ninetyOne.N n = if n > 100 then n - 10 else 91 :=
    fun n => (ninetyOne.Aux.N_value n).property
  intro n
  induction n using (InvImage.wf (fun x : Nat => 101 - x) Nat.lt_wfRel.wf).induction with
  | h n ih =>
    unfold n_v
    apply recStep
    intro u hu
    have arg : ∀ e, ml_translator.Eval (write (mlit "v1") u e)
        (ast.Var (Short (mlit "v1"))) (NUM n) := by
      intro e; rw [Eval_Var_SIMP, if_pos rfl]; exact hu
    apply Aux.M5PartA.ifBool (Eval_NUM_GREATER _ _ _ n 100 (arg _) (Eval_Val_NUM _ 100))
    · intro h
      rw [value,if_pos h]
      exact Eval_NUM_SUB _ _ _ 10 n (arg _) (Eval_Val_NUM _ 10) (show 10 ≤ n by omega)
    intro h
    have call : ∀ m, 101 - m < 101 - n → ∀ e,
        ml_translator.Eval (write (mlit "v1") u (write (mlit "n") n_v e))
          (ast.Var (Short (mlit "n")))
          (Arrow (ml_translator.Eq NUM m) NUM ninetyOne.N) := by
      intro m hm e
      rw [Eval_Var_SIMP,if_neg (by simp +decide [mlit]),Eval_Var_SIMP,if_pos rfl]
      rintro _ w ⟨rfl,hw⟩
      exact ih m hm w hw
    have step : ninetyOne.N n = ninetyOne.N (ninetyOne.N (n+11)) := by
      rw [value n, value (ninetyOne.N _), value (n+11)]
      repeat' first | omega | split
    rw [step]
    apply Eval_Arrow (ml_translator.Eq NUM (ninetyOne.N (n+11))) NUM ninetyOne.N
    · exact call _ (by rw [value]; split <;> omega) _
    apply Eval_Eq
    apply Eval_Arrow (ml_translator.Eq NUM (n+11)) NUM ninetyOne.N
    · exact call _ (by omega) _
    apply Eval_Eq
    exact Eval_NUM_ADD _ _ _ n 11 (arg _) (Eval_Val_NUM _ 11)

end example_91

