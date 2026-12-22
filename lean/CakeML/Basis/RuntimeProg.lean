import CakeML.Characteristic.CfDiv
import CakeML.Basis.Pure.Mloption

noncomputable section
open Classical
namespace RuntimeProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfDiv std_prelude
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀u. fullGC u = force_unit_type u (force_gc_to_run 0 0) -/
def fullGC (u : Unit) := force_unit_type u (force_gc_to_run 0 0)
/- HOL4: ∀u. fail u = force_unit_type u (force_out_of_memory_error u) -/
def fail (u : Unit) := force_unit_type u (force_out_of_memory_error u)
/- HOL4: ∀s. debugMsg s = empty_ffi s -/
def debugMsg := empty_ffi
/- HOL4: fullgc_v =
  Closure (merge_env empty_env (merge_env cfDiv_env init_env)) «v1»
    (Mat (Var (Short «v1»)) [(Pcon NONE [],App ConfigGC [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def fullgc_v : v :=
  Closure (merge_env empty_env (merge_env cfDiv_env init_env)) (mlit "v1") (ast.Mat (ast.Var (Short (mlit "v1"))) [(ast.Pcon none [],ast.App ConfigGC [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: RuntimeProg_env = write «fullGC» fullgc_v empty_env -/
def RuntimeProg_env : sem_env v :=
  write (mlit "fullGC") fullgc_v empty_env
/- HOL4: fail_v =
  Closure (merge_env RuntimeProg_env (merge_env cfDiv_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon NONE [],
         Let (SOME «a») (Var (Short «v1»))
           (Let (SOME «n») (Lit (IntLit 18446744073709551616))
              (Let NONE (App Aalloc [Var (Short «n»); Var (Short «n»)]) (Var (Short «a»)))))]) -/
def fail_v : v :=
  Closure (merge_env RuntimeProg_env (merge_env cfDiv_env init_env)) (mlit "v1") (ast.Mat (ast.Var (Short (mlit "v1"))) [(ast.Pcon none [], ast.Let (some (mlit "a")) (ast.Var (Short (mlit "v1"))) (ast.Let (some (mlit "n")) (ast.Lit (ast.IntLit 18446744073709551616)) (ast.Let none (ast.App Aalloc [ast.Var (Short (mlit "n")), ast.Var (Short (mlit "n"))]) (ast.Var (Short (mlit "a"))))))])
/- HOL4: RuntimeProg_env_0 = write «fail» fail_v RuntimeProg_env -/
def RuntimeProg_env_0 : sem_env v :=
  write (mlit "fail") fail_v RuntimeProg_env
/- HOL4: debugmsg_v =
  Closure (merge_env RuntimeProg_env_0 (merge_env cfDiv_env init_env)) «v1»
    (App (FFI «») [Var (Short «v1»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]) -/
def debugmsg_v : v :=
  Closure (merge_env RuntimeProg_env_0 (merge_env cfDiv_env init_env)) (mlit "v1") (ast.App (FFI (mlit "")) [ast.Var (Short (mlit "v1")), ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]])
/- HOL4: RuntimeProg_env_1 = write «debugMsg» debugmsg_v RuntimeProg_env_0 -/
def RuntimeProg_env_1 : sem_env v :=
  write (mlit "debugMsg") debugmsg_v RuntimeProg_env_0
/- HOL4: Runtime_exit_v =
  Recclosure (merge_env RuntimeProg_env_1 (merge_env cfDiv_env init_env))
    [(«exit»,«i»,
      Let (SOME «y») (App (FromTo IntT (WordT W8)) [Var (Short «i»)])
        (Let (SOME «x») (App Aw8alloc [Lit (IntLit 1); Var (Short «y»)])
           (App (FFI «exit») [Lit (StrLit «»); Var (Short «x»)])))] «exit» -/
def Runtime_exit_v : v :=
  Recclosure (merge_env RuntimeProg_env_1 (merge_env cfDiv_env init_env)) [((mlit "exit"),(mlit "i"), ast.Let (some (mlit "y")) (ast.App (ast.FromTo IntT (WordT W8)) [ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit "x")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "y"))]) (ast.App (FFI (mlit "exit")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "x"))])))] (mlit "exit")
/- HOL4: RuntimeProg_env_2 = write «exit» Runtime_exit_v RuntimeProg_env_1 -/
def RuntimeProg_env_2 : sem_env v :=
  write (mlit "exit") Runtime_exit_v RuntimeProg_env_1
/- HOL4: Runtime_abort_v =
  Recclosure (merge_env RuntimeProg_env_2 (merge_env cfDiv_env init_env))
    [(«abort»,«u»,Mat (Var (Short «u»)) [(Pcon NONE [],App Opapp [Var (Short «exit»); Lit (IntLit 1)])])] «abort» -/
def Runtime_abort_v : v :=
  Recclosure (merge_env RuntimeProg_env_2 (merge_env cfDiv_env init_env)) [((mlit "abort"),(mlit "u"),ast.Mat (ast.Var (Short (mlit "u"))) [(ast.Pcon none [],ast.App Opapp [ast.Var (Short (mlit "exit")), ast.Lit (ast.IntLit 1)])])] (mlit "abort")
/- HOL4: RuntimeProg_env_3 = write «abort» Runtime_abort_v RuntimeProg_env_2 -/
def RuntimeProg_env_3 : sem_env v :=
  write (mlit "abort") Runtime_abort_v RuntimeProg_env_2
/- HOL4: Runtime_assert_v =
  Recclosure (merge_env RuntimeProg_env_3 (merge_env cfDiv_env init_env))
    [(«assert»,«cond»,
      Fun «msg»
        (If (Var (Short «cond»)) (Con NONE [])
           (Let NONE (App Opapp [Var (Short «debugMsg»); Var (Short «msg»)])
              (Let (SOME « v0») (Con NONE []) (App Opapp [Var (Short «abort»); Var (Short « v0»)])))))] «assert» -/
def Runtime_assert_v : v :=
  Recclosure (merge_env RuntimeProg_env_3 (merge_env cfDiv_env init_env)) [((mlit "assert"),(mlit "cond"), ast.Fun (mlit "msg") (ast.If (ast.Var (Short (mlit "cond"))) (ast.Con none []) (ast.Let none (ast.App Opapp [ast.Var (Short (mlit "debugMsg")), ast.Var (Short (mlit "msg"))]) (ast.Let (some (mlit " v0")) (ast.Con none []) (ast.App Opapp [ast.Var (Short (mlit "abort")), ast.Var (Short (mlit " v0"))])))))] (mlit "assert")
/- HOL4: RuntimeProg_env_4 = write «assert» Runtime_assert_v RuntimeProg_env_3 -/
def RuntimeProg_env_4 : sem_env v :=
  write (mlit "assert") Runtime_assert_v RuntimeProg_env_3
/- HOL4: Runtime_customFFI_v =
  Recclosure (merge_env RuntimeProg_env_4 (merge_env cfDiv_env init_env))
    [(«customFFI»,«str_arg»,Fun «arr_arg» (App (FFI «custom») [Var (Short «str_arg»); Var (Short «arr_arg»)]))]
    «customFFI» -/
def Runtime_customFFI_v : v :=
  Recclosure (merge_env RuntimeProg_env_4 (merge_env cfDiv_env init_env)) [((mlit "customFFI"),(mlit "str_arg"),ast.Fun (mlit "arr_arg") (ast.App (FFI (mlit "custom")) [ast.Var (Short (mlit "str_arg")), ast.Var (Short (mlit "arr_arg"))]))] (mlit "customFFI")
/- HOL4: RuntimeProg_env_5 = write «customFFI» Runtime_customFFI_v RuntimeProg_env_4 -/
def RuntimeProg_env_5 : sem_env v :=
  write (mlit "customFFI") Runtime_customFFI_v RuntimeProg_env_4
/- HOL4: Runtime_ptrEq_v =
  Recclosure (merge_env RuntimeProg_env_5 (merge_env cfDiv_env init_env))
    [(«ptrEq»,«x»,Fun «y» (App PtrEq [Var (Short «x»); Var (Short «y»)]))] «ptrEq» -/
def Runtime_ptrEq_v : v :=
  Recclosure (merge_env RuntimeProg_env_5 (merge_env cfDiv_env init_env)) [((mlit "ptrEq"),(mlit "x"),ast.Fun (mlit "y") (ast.App ast.PtrEq [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))] (mlit "ptrEq")
/- HOL4: RuntimeProg_env_6 = write «ptrEq» Runtime_ptrEq_v RuntimeProg_env_5 -/
def RuntimeProg_env_6 : sem_env v :=
  write (mlit "ptrEq") Runtime_ptrEq_v RuntimeProg_env_5
/- HOL4: RuntimeProg_env_7 = write_mod «Runtime» RuntimeProg_env_6 cfDiv_env -/
def RuntimeProg_env_7 : sem_env v :=
  write_mod (mlit "Runtime") RuntimeProg_env_6 cfDiv_env

private structure TemporaryCode where
  temp_fullgc_code : ast.exp
  temp_fail_code : ast.exp
  temp_debugmsg_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: RuntimeProg$@temp____fullgc_code____ : exp -/
def temp_fullgc_code : ast.exp := temporaryCode.temp_fullgc_code
/- HOL4: RuntimeProg$@temp____fail_code____ : exp -/
def temp_fail_code : ast.exp := temporaryCode.temp_fail_code
/- HOL4: RuntimeProg$@temp____debugmsg_code____ : exp -/
def temp_debugmsg_code : ast.exp := temporaryCode.temp_debugmsg_code


end RuntimeProg
