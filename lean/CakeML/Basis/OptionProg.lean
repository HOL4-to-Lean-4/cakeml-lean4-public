import CakeML.Basis.RuntimeProg
import CakeML.Basis.Pure.Mloption

noncomputable section
open Classical
namespace OptionProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open RuntimeProg cfDiv std_prelude
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀v. the_side v ⇔ v ≠ NONE ∧ ∃x. v = SOME x -/
def the_side (o : Option α) := o ≠ none
/- HOL4: getopt_v =
  Closure (merge_env empty_env (merge_env RuntimeProg_env_7 init_env)) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Var (Short «v2»)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def getopt_v : v :=
  Closure (merge_env empty_env (merge_env RuntimeProg_env_7 init_env)) (mlit "v3") (ast.Fun (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v2"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))]))
/- HOL4: OptionProg_env = write «getOpt» getopt_v empty_env -/
def OptionProg_env : sem_env v :=
  write (mlit "getOpt") getopt_v empty_env
/- HOL4: is_some_v =
  Closure (merge_env OptionProg_env (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_some_v : v :=
  Closure (merge_env OptionProg_env (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: OptionProg_env_0 = write «isSome» is_some_v OptionProg_env -/
def OptionProg_env_0 : sem_env v :=
  write (mlit "isSome") is_some_v OptionProg_env
/- HOL4: the_v =
  Closure (merge_env OptionProg_env_0 (merge_env RuntimeProg_env_7 init_env)) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «None»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def the_v : v :=
  Closure (merge_env OptionProg_env_0 (merge_env RuntimeProg_env_7 init_env)) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: OptionProg_env_1 = write «valOf» the_v OptionProg_env_0 -/
def OptionProg_env_1 : sem_env v :=
  write (mlit "valOf") the_v OptionProg_env_0
/- HOL4: option_join_v =
  Closure (merge_env OptionProg_env_1 (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def option_join_v : v :=
  Closure (merge_env OptionProg_env_1 (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: OptionProg_env_2 = write «join» option_join_v OptionProg_env_1 -/
def OptionProg_env_2 : sem_env v :=
  write (mlit "join") option_join_v OptionProg_env_1
/- HOL4: option_map_v =
  Closure (merge_env OptionProg_env_2 (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            Con (SOME (Short «Some»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def option_map_v : v :=
  Closure (merge_env OptionProg_env_2 (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Some"))) [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: OptionProg_env_3 = write «map» option_map_v OptionProg_env_2 -/
def OptionProg_env_3 : sem_env v :=
  write (mlit "map") option_map_v OptionProg_env_2
/- HOL4: mappartial_v =
  Closure (merge_env OptionProg_env_3 (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «v2»); Var (Short «v1»)])])) -/
def mappartial_v : v :=
  Closure (merge_env OptionProg_env_3 (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: OptionProg_env_4 = write «mapPartial» mappartial_v OptionProg_env_3 -/
def OptionProg_env_4 : sem_env v :=
  write (mlit "mapPartial") mappartial_v OptionProg_env_3
/- HOL4: compose_v =
  Closure (merge_env OptionProg_env_4 (merge_env RuntimeProg_env_7 init_env)) «v3»
    (Fun «v4»
       (Fun «v2»
          (Mat (App Opapp [Var (Short «v4»); Var (Short «v2»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Con (SOME (Short «Some»)) [App Opapp [Var (Short «v3»); Var (Short «v1»)]])]))) -/
def compose_v : v :=
  Closure (merge_env OptionProg_env_4 (merge_env RuntimeProg_env_7 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Mat (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Some"))) [ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])])))
/- HOL4: OptionProg_env_5 = write «compose» compose_v OptionProg_env_4 -/
def OptionProg_env_5 : sem_env v :=
  write (mlit "compose") compose_v OptionProg_env_4
/- HOL4: composepartial_v =
  Closure (merge_env OptionProg_env_5 (merge_env RuntimeProg_env_7 init_env)) «v3»
    (Fun «v4»
       (Fun «v2»
          (Mat (App Opapp [Var (Short «v4»); Var (Short «v2»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «v3»); Var (Short «v1»)])]))) -/
def composepartial_v : v :=
  Closure (merge_env OptionProg_env_5 (merge_env RuntimeProg_env_7 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Mat (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))])])))
/- HOL4: OptionProg_env_6 = write «composePartial» composepartial_v OptionProg_env_5 -/
def OptionProg_env_6 : sem_env v :=
  write (mlit "composePartial") composepartial_v OptionProg_env_5
/- HOL4: is_none_v =
  Closure (merge_env OptionProg_env_6 (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_none_v : v :=
  Closure (merge_env OptionProg_env_6 (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: OptionProg_env_7 = write «isNone» is_none_v OptionProg_env_6 -/
def OptionProg_env_7 : sem_env v :=
  write (mlit "isNone") is_none_v OptionProg_env_6
/- HOL4: option_map2_v =
  Closure (merge_env OptionProg_env_7 (merge_env RuntimeProg_env_7 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (Log Andalso (App Opapp [Var (Short «isSome»); Var (Short «v2»)])
                (App Opapp [Var (Short «isSome»); Var (Short «v3»)]))
             (Con (SOME (Short «Some»))
                [App Opapp
                   [App Opapp [Var (Short «v1»); App Opapp [Var (Short «valOf»); Var (Short «v2»)]];
                    App Opapp [Var (Short «valOf»); Var (Short «v3»)]]]) (Con (SOME (Short «None»)) [])))) -/
def option_map2_v : v :=
  Closure (merge_env OptionProg_env_7 (merge_env RuntimeProg_env_7 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.Log Andalso (ast.App Opapp [ast.Var (Short (mlit "isSome")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.Var (Short (mlit "isSome")), ast.Var (Short (mlit "v3"))])) (ast.Con (some (Short (mlit "Some"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.Var (Short (mlit "valOf")), ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.Var (Short (mlit "valOf")), ast.Var (Short (mlit "v3"))]]]) (ast.Con (some (Short (mlit "None"))) []))))
/- HOL4: OptionProg_env_8 = write «map2» option_map2_v OptionProg_env_7 -/
def OptionProg_env_8 : sem_env v :=
  write (mlit "map2") option_map2_v OptionProg_env_7
/- HOL4: compare_v =
  Closure (merge_env OptionProg_env_8 (merge_env RuntimeProg_env_7 init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «None»)) [],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Equal»)) []);
                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Less»)) [])]);
              (Pcon (SOME (Short «Some»)) [Pvar «v3»],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Greater»)) []);
                  (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                   App Opapp [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»)])])]))) -/
def compare_v : v :=
  Closure (merge_env OptionProg_env_8 (merge_env RuntimeProg_env_7 init_env)) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "Equal"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))])])])))
/- HOL4: OptionProg_env_9 = write «compare» compare_v OptionProg_env_8 -/
def OptionProg_env_9 : sem_env v :=
  write (mlit "compare") compare_v OptionProg_env_8
/- HOL4: filter_v =
  Closure (merge_env OptionProg_env_9 (merge_env RuntimeProg_env_7 init_env)) «v2»
    (Fun «v1»
       (If (App Opapp [Var (Short «v2»); Var (Short «v1»)]) (Con (SOME (Short «Some»)) [Var (Short «v1»)])
          (Con (SOME (Short «None»)) []))) -/
def filter_v : v :=
  Closure (merge_env OptionProg_env_9 (merge_env RuntimeProg_env_7 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "None"))) [])))
/- HOL4: OptionProg_env_10 = write «filter» filter_v OptionProg_env_9 -/
def OptionProg_env_10 : sem_env v :=
  write (mlit "filter") filter_v OptionProg_env_9
/- HOL4: OptionProg_env_11 = write_mod «Option» OptionProg_env_10 RuntimeProg_env_7 -/
def OptionProg_env_11 : sem_env v :=
  write_mod (mlit "Option") OptionProg_env_10 RuntimeProg_env_7

private structure TemporaryCode where
  temp_the_code : ast.exp
  temp_option_map_code : ast.exp
  temp_option_map2_code : ast.exp
  temp_option_join_code : ast.exp
  temp_mappartial_code : ast.exp
  temp_is_some_code : ast.exp
  temp_is_none_code : ast.exp
  temp_getopt_code : ast.exp
  temp_filter_code : ast.exp
  temp_composepartial_code : ast.exp
  temp_compose_code : ast.exp
  temp_compare_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: OptionProg$@temp____the_code____ : exp -/
def temp_the_code : ast.exp := temporaryCode.temp_the_code
/- HOL4: OptionProg$@temp____option_map_code____ : exp -/
def temp_option_map_code : ast.exp := temporaryCode.temp_option_map_code
/- HOL4: OptionProg$@temp____option_map2_code____ : exp -/
def temp_option_map2_code : ast.exp := temporaryCode.temp_option_map2_code
/- HOL4: OptionProg$@temp____option_join_code____ : exp -/
def temp_option_join_code : ast.exp := temporaryCode.temp_option_join_code
/- HOL4: OptionProg$@temp____mappartial_code____ : exp -/
def temp_mappartial_code : ast.exp := temporaryCode.temp_mappartial_code
/- HOL4: OptionProg$@temp____is_some_code____ : exp -/
def temp_is_some_code : ast.exp := temporaryCode.temp_is_some_code
/- HOL4: OptionProg$@temp____is_none_code____ : exp -/
def temp_is_none_code : ast.exp := temporaryCode.temp_is_none_code
/- HOL4: OptionProg$@temp____getopt_code____ : exp -/
def temp_getopt_code : ast.exp := temporaryCode.temp_getopt_code
/- HOL4: OptionProg$@temp____filter_code____ : exp -/
def temp_filter_code : ast.exp := temporaryCode.temp_filter_code
/- HOL4: OptionProg$@temp____composepartial_code____ : exp -/
def temp_composepartial_code : ast.exp := temporaryCode.temp_composepartial_code
/- HOL4: OptionProg$@temp____compose_code____ : exp -/
def temp_compose_code : ast.exp := temporaryCode.temp_compose_code
/- HOL4: OptionProg$@temp____compare_code____ : exp -/
def temp_compare_code : ast.exp := temporaryCode.temp_compare_code


end OptionProg
