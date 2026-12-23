/-
  Auxiliary (part C of the saved certificates): the functions of `monadic_doubleArgProg`.
-/
import CakeML.Aux.MCUPartC.MonRules
import CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open _root_.Aux.M7PartE
set_option maxRecDepth 8192

variable {φ : Type}

theorem c_monadic_doubleArgProg_double_v : Arrow NUM NUM monadic_doubleArgProg.double monadic_doubleArgProg.double_v := by
  refine recA1 id rfl rfl ?_
  intro n ih u hu
  cases n with
  | zero => mc [ih]
  | succ n => mc [ih]

theorem c_monadic_doubleArgProg_double_tail_rec_aux_v :
    Arrow NUM (Arrow NUM NUM) monadic_doubleArgProg.double_tail_rec_aux monadic_doubleArgProg.double_tail_rec_aux_v := by
  refine recA2 (fun n _ => n) rfl rfl ?_
  intro n c ih u w hu hw
  cases n with
  | zero => mc [ih]
  | succ n => mc [ih]

theorem c_monadic_doubleArgProg_double_tail_rec_v :
    Arrow NUM NUM monadic_doubleArgProg.double_tail_rec monadic_doubleArgProg.double_tail_rec_v := by
  mc []
  all_goals (subst_vars; rfl)

theorem doubleRefPure : Arrow NUM NUM (fun n => 2*n) monadic_doubleArgProg.double_ref_v := by
  refine recA1 id rfl rfl ?_
  intro n ih u hu
  mc [ih]

theorem doubleRefRun (n : Nat) (t : monadic_doubleArgProg.state_num_refs) :
    (monadic_doubleArgProg.double_ref n : M _ Nat Unit) t = (M_success (2*n),t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [monadic_doubleArgProg.double_ref, st_ex_bind, ih]; rfl

theorem doubleRef (p : ffi_proj φ) :
    ArrowP False (monadic_doubleArgProg.STATE_NUM_REFS,p) (PURE NUM) (MONAD NUM UNIT_TYPE)
      monadic_doubleArgProg.double_ref monadic_doubleArgProg.double_ref_v :=
  monPure doubleRefPure doubleRefRun

end Aux.MCUPartC
