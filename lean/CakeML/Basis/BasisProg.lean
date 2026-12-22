-- Translation of CakeML `basis/basisProgScript.sml` (milestone 7).
import CakeML.Basis.Programs
import CakeML.Basis.RatProg
import CakeML.Aux.M7PartC.Heap
import CakeML.Aux.M7PartC.Decls
import CakeML.Basis.CommandLineProof
import CakeML.Basis.TextIOProof
import CakeML.Basis.RuntimeProof
import CakeML.Basis.PrettyPrinterProg
import CakeML.Basis.AstSexpProg
import CakeML.Prelude.Specification

noncomputable section
open Classical
namespace basisProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude (APP_LIST_v APP_LIST_TYPE)
open PrettyPrinterProg AstSexpProg
open TextIOProg (raw_stdin_po TextIO_print_v)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: (∀t_'a_v l. APP_LIST_ANN_v t_'a_v (BigList l) = Conv (SOME (TypeStamp «Biglist» 40 0)) [LIST_v t_'a_v l]) ∧
  (∀t_'a_v a a0.
     APP_LIST_ANN_v t_'a_v (BigAppend a a0) =
     Conv (SOME (TypeStamp «Bigappend» 40 1)) [APP_LIST_ANN_v t_'a_v a; APP_LIST_ANN_v t_'a_v a0]) ∧
  ∀t_'a_v a. APP_LIST_ANN_v t_'a_v (Small a) = Conv (SOME (TypeStamp «Small» 40 2)) [APP_LIST_v t_'a_v a] -/
def APP_LIST_ANN_v (t_'a_v : α → v) : mlstring.app_list_ann α → v
  | .BigList l => Conv (some (TypeStamp (mlit "Biglist") 40 0)) [LIST_v t_'a_v l]
  | .BigAppend a a0 => Conv (some (TypeStamp (mlit "Bigappend") 40 1)) [APP_LIST_ANN_v t_'a_v a, APP_LIST_ANN_v t_'a_v a0]
  | .Small a => Conv (some (TypeStamp (mlit "Small") 40 2)) [APP_LIST_v t_'a_v a]
/- HOL4: (∀a x_1_x1_1_ v.
     APP_LIST_ANN_TYPE a (BigList x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Biglist» 40 0)) [v3_1] ∧ LIST_TYPE a x_1_x1_1_ v3_1) ∧
  (∀a x_3_x2_1_ x_2_x2_2_ v.
     APP_LIST_ANN_TYPE a (BigAppend x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Bigappend» 40 1)) [v2_1; v2_2] ∧ APP_LIST_ANN_TYPE a x_3_x2_1_ v2_1 ∧
       APP_LIST_ANN_TYPE a x_2_x2_2_ v2_2) ∧
  ∀a x_4_x3_1_ v.
    APP_LIST_ANN_TYPE a (Small x_4_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Small» 40 2)) [v1_1] ∧ APP_LIST_TYPE a x_4_x3_1_ v1_1 -/
def APP_LIST_ANN_TYPE (a : α → v → Prop) : mlstring.app_list_ann α → v → Prop
  | .BigList x_1_x1_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Biglist") 40 0)) [v3_1])) ∧ (LIST_TYPE a x_1_x1_1_ v3_1)
  | .BigAppend x_3_x2_1_ x_2_x2_2_, v => ∃ v2_1 v2_2, (v = (Conv (some (TypeStamp (mlit "Bigappend") 40 1)) [v2_1, v2_2])) ∧ ((APP_LIST_ANN_TYPE a x_3_x2_1_ v2_1) ∧ (APP_LIST_ANN_TYPE a x_2_x2_2_ v2_2))
  | .Small x_4_x3_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Small") 40 2)) [v1_1])) ∧ (APP_LIST_TYPE a x_4_x3_1_ v1_1)
/- HOL4: basisProg_env = write «print» TextIO_print_v AstSexpProg_env_53 -/
def basisProg_env : sem_env v :=
  write (mlit "print") TextIO_print_v AstSexpProg_env_53
/- HOL4: sum_sizes_v =
  Recclosure (merge_env empty_env (merge_env basisProg_env init_env))
    [(«sum_sizes»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «sum_sizes»); Var (Short «v1»)];
                App (Arith Add IntT) [App Strlen [Var (Short «v2»)]; Var (Short «v3»)]])]))] «sum_sizes» -/
def sum_sizes_v : v :=
  Recclosure (merge_env empty_env (merge_env basisProg_env init_env)) [((mlit "sum_sizes"), (mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "sum_sizes")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Strlen [ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]])]))] (mlit "sum_sizes")
/- HOL4: basisProg_env_0 = write «sum_sizes» sum_sizes_v empty_env -/
def basisProg_env_0 : sem_env v :=
  write (mlit "sum_sizes") sum_sizes_v empty_env
/- HOL4: basisProg_env_1 =
  write_cons «Small» (1,TypeStamp «Small» 40 2)
    (write_cons «Bigappend» (2,TypeStamp «Bigappend» 40 1)
       (write_cons «Biglist» (1,TypeStamp «Biglist» 40 0) basisProg_env_0)) -/
def basisProg_env_1 : sem_env v :=
  write_cons (mlit "Small") (1, TypeStamp (mlit "Small") 40 2) (write_cons (mlit "Bigappend") (2, TypeStamp (mlit "Bigappend") 40 1) (write_cons (mlit "Biglist") (1, TypeStamp (mlit "Biglist") 40 0) basisProg_env_0))
/- HOL4: make_app_list_ann_v =
  Recclosure (merge_env basisProg_env_1 (merge_env basisProg_env init_env))
    [(«make_app_list_ann»,«v12»,
      Mat (Var (Short «v12»))
        [(Pcon (SOME (Short «List»)) [Pvar «v2»],
          Let (SOME «v1») (App Opapp [App Opapp [Var (Short «sum_sizes»); Var (Short «v2»)]; Lit (IntLit 0)])
            (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 2048)])
               (Con NONE [Con (SOME (Short «Small»)) [Var (Short «v12»)]; Var (Short «v1»)])
               (Con NONE [Con (SOME (Short «Biglist»)) [Var (Short «v2»)]; Var (Short «v1»)])));
         (Pcon (SOME (Short «Append»)) [Pvar «v11»; Pvar «v10»],
          Let (SOME «v9») (App Opapp [Var (Short «make_app_list_ann»); Var (Short «v11»)])
            (Mat (Var (Short «v9»))
               [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                 Let (SOME «v6») (App Opapp [Var (Short «make_app_list_ann»); Var (Short «v10»)])
                   (Mat (Var (Short «v6»))
                      [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                        Let (SOME «v3») (App (Arith Add IntT) [Var (Short «v7»); Var (Short «v4»)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 2048)])
                             (Con NONE [Con (SOME (Short «Small»)) [Var (Short «v12»)]; Var (Short «v3»)])
                             (Con NONE
                                [Con (SOME (Short «Bigappend»)) [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v3»)])))]))]));
         (Pcon (SOME (Short «Nil»)) [],Con NONE [Con (SOME (Short «Small»)) [Var (Short «v12»)]; Lit (IntLit 0)])])]
    «make_app_list_ann» -/
def make_app_list_ann_v : v :=
  Recclosure (merge_env basisProg_env_1 (merge_env basisProg_env init_env)) [((mlit "make_app_list_ann"), (mlit "v12"), ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "List"))) [ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "sum_sizes")), ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2048)]) (ast.Con none [ast.Con (some (Short (mlit "Small"))) [ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v1"))]) (ast.Con none [ast.Con (some (Short (mlit "Biglist"))) [ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))), (ast.Pcon (some (Short (mlit "Append"))) [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Let (some (mlit "v9")) (ast.App ast.Opapp [ast.Var (Short (mlit "make_app_list_ann")), ast.Var (Short (mlit "v11"))]) (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Let (some (mlit "v6")) (ast.App ast.Opapp [ast.Var (Short (mlit "make_app_list_ann")), ast.Var (Short (mlit "v10"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 2048)]) (ast.Con none [ast.Con (some (Short (mlit "Small"))) [ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v3"))]) (ast.Con none [ast.Con (some (Short (mlit "Bigappend"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))])))]))])), (ast.Pcon (some (Short (mlit "Nil"))) [], ast.Con none [ast.Con (some (Short (mlit "Small"))) [ast.Var (Short (mlit "v12"))], ast.Lit (ast.IntLit 0)])])] (mlit "make_app_list_ann")
/- HOL4: basisProg_env_2 = write «make_app_list_ann» make_app_list_ann_v basisProg_env_1 -/
def basisProg_env_2 : sem_env v :=
  write (mlit "make_app_list_ann") make_app_list_ann_v basisProg_env_1
/- HOL4: shrink_v =
  Recclosure (merge_env basisProg_env_2 (merge_env basisProg_env init_env))
    [(«shrink»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «Biglist»)) [Pvar «v1»],Con (SOME (Short «List»)) [Var (Short «v1»)]);
         (Pcon (SOME (Short «Bigappend»)) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Append»))
            [App Opapp [Var (Short «shrink»); Var (Short «v3»)]; App Opapp [Var (Short «shrink»); Var (Short «v2»)]]);
         (Pcon (SOME (Short «Small»)) [Pvar «v4»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [App Strcat [App Opapp [Var (Short «append»); Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]])])]
    «shrink» -/
def shrink_v : v :=
  Recclosure (merge_env basisProg_env_2 (merge_env basisProg_env init_env)) [((mlit "shrink"), (mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Biglist"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "List"))) [ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Bigappend"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Append"))) [ast.App ast.Opapp [ast.Var (Short (mlit "shrink")), ast.Var (Short (mlit "v3"))], ast.App ast.Opapp [ast.Var (Short (mlit "shrink")), ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "Small"))) [ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "List"))) [ast.Con (some (Short (mlit "::"))) [ast.App ast.Strcat [ast.App ast.Opapp [ast.Var (Short (mlit "append")), ast.Var (Short (mlit "v4"))]], ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "shrink")
/- HOL4: basisProg_env_3 = write «shrink» shrink_v basisProg_env_2 -/
def basisProg_env_3 : sem_env v :=
  write (mlit "shrink") shrink_v basisProg_env_2
/- HOL4: str_app_list_opt_v =
  Closure (merge_env basisProg_env_3 (merge_env basisProg_env init_env)) «v4»
    (Let (SOME «v3») (App Opapp [Var (Short «make_app_list_ann»); Var (Short «v4»)])
       (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «shrink»); Var (Short «v2»)])])) -/
def str_app_list_opt_v : v :=
  Closure (merge_env basisProg_env_3 (merge_env basisProg_env init_env)) (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "make_app_list_ann")), ast.Var (Short (mlit "v4"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "shrink")), ast.Var (Short (mlit "v2"))])]))
/- HOL4: basisProg_env_4 = write «str_app_list_opt» str_app_list_opt_v basisProg_env_3 -/
def basisProg_env_4 : sem_env v :=
  write (mlit "str_app_list_opt") str_app_list_opt_v basisProg_env_3
/- HOL4: print_app_list_aux_v =
  Recclosure (merge_env basisProg_env_4 (merge_env basisProg_env init_env))
    [(«print_app_list_aux»,«ls»,
      Mat (Var (Short «ls»))
        [(Pcon (SOME (Short «Nil»)) [],Con NONE []);
         (Pcon (SOME (Short «List»)) [Pvar «ls»],App Opapp [Var (Long «TextIO» (Short «print_list»)); Var (Short «ls»)]);
         (Pcon (SOME (Short «Append»)) [Pvar «l1»; Pvar «l2»],
          Let NONE (App Opapp [Var (Short «print_app_list_aux»); Var (Short «l1»)])
            (App Opapp [Var (Short «print_app_list_aux»); Var (Short «l2»)]))])] «print_app_list_aux» -/
def print_app_list_aux_v : v :=
  Recclosure (merge_env basisProg_env_4 (merge_env basisProg_env init_env)) [((mlit "print_app_list_aux"), (mlit "ls"), ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "Nil"))) [], ast.Con none []), (ast.Pcon (some (Short (mlit "List"))) [ast.Pvar (mlit "ls")], ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print_list"))), ast.Var (Short (mlit "ls"))]), (ast.Pcon (some (Short (mlit "Append"))) [ast.Pvar (mlit "l1"), ast.Pvar (mlit "l2")], ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "print_app_list_aux")), ast.Var (Short (mlit "l1"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "print_app_list_aux")), ast.Var (Short (mlit "l2"))]))])] (mlit "print_app_list_aux")
/- HOL4: basisProg_env_5 = write «print_app_list_aux» print_app_list_aux_v basisProg_env_4 -/
def basisProg_env_5 : sem_env v :=
  write (mlit "print_app_list_aux") print_app_list_aux_v basisProg_env_4
/- HOL4: print_app_list_v =
  Recclosure (merge_env empty_env (merge_env basisProg_env_5 (merge_env basisProg_env init_env)))
    [(«print_app_list»,«ls»,
      Let (SOME « v0») (App Opapp [Var (Short «str_app_list_opt»); Var (Short «ls»)])
        (App Opapp [Var (Short «print_app_list_aux»); Var (Short « v0»)]))] «print_app_list» -/
def print_app_list_v : v :=
  Recclosure (merge_env empty_env (merge_env basisProg_env_5 (merge_env basisProg_env init_env))) [((mlit "print_app_list"), (mlit "ls"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "str_app_list_opt")), ast.Var (Short (mlit "ls"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "print_app_list_aux")), ast.Var (Short (mlit " v0"))]))] (mlit "print_app_list")
/- HOL4: basisProg_env_6 = write «print_app_list» print_app_list_v empty_env -/
def basisProg_env_6 : sem_env v :=
  write (mlit "print_app_list") print_app_list_v empty_env
/- HOL4: basisProg_env_7 = merge_env basisProg_env_6 basisProg_env -/
def basisProg_env_7 : sem_env v :=
  merge_env basisProg_env_6 basisProg_env
/- HOL4: print_int_v =
  Recclosure (merge_env basisProg_env_7 init_env)
    [(«print_int»,«i»,
      Let (SOME « v0») (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «i»)])
        (App Opapp [Var (Long «TextIO» (Short «print»)); Var (Short « v0»)]))] «print_int» -/
def print_int_v : v :=
  Recclosure (merge_env basisProg_env_7 init_env) [((mlit "print_int"), (mlit "i"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "i"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print"))), ast.Var (Short (mlit " v0"))]))] (mlit "print_int")
/- HOL4: basisProg_env_8 = write «print_int» print_int_v basisProg_env_7 -/
def basisProg_env_8 : sem_env v :=
  write (mlit "print_int") print_int_v basisProg_env_7
/- HOL4: print_pp_v =
  Recclosure (merge_env basisProg_env_8 init_env)
    [(«print_pp»,«pp»,
      Let (SOME « v0») (App Opapp [Var (Long «PrettyPrinter» (Short «toAppList»)); Var (Short «pp»)])
        (App Opapp [Var (Short «print_app_list»); Var (Short « v0»)]))] «print_pp» -/
def print_pp_v : v :=
  Recclosure (merge_env basisProg_env_8 init_env) [((mlit "print_pp"), (mlit "pp"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "toAppList"))), ast.Var (Short (mlit "pp"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "print_app_list")), ast.Var (Short (mlit " v0"))]))] (mlit "print_pp")
/- HOL4: basisProg_env_9 = write «print_pp» print_pp_v basisProg_env_8 -/
def basisProg_env_9 : sem_env v :=
  write (mlit "print_pp") print_pp_v basisProg_env_8
/- HOL4: ∀ffi po.
    basisProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 40; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def basisProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 40, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    basisProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def basisProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: Definition basis_def: basis = ^basis_prog
   The program is converted from the exported HOL4 term by a script and compared with it token by token (CakeML/Basis/Programs.lean). -/
def basis : List ast.dec := Aux.Programs.basis

private structure TemporaryCode where
  temp_str_app_list_opt_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: basisProg$@temp____str_app_list_opt_code____ : exp -/
def temp_str_app_list_opt_code : ast.exp := temporaryCode.temp_str_app_list_opt_code

section SpecificationTheorems
open _root_.Aux.M7PartC
set_option autoImplicit false
open set_sep cfHeapsBase cfApp fsFFI fsFFIProps TextIOProof
variable {β : Type}

/- HOL4: (LIST_TYPE STRING_TYPE ⟶ NUM ⟶ NUM) sum_sizes sum_sizes_v -/
theorem sum_sizes_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow NUM NUM) mlstring.sum_sizes sum_sizes_v := by
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    apply Eval_Fun
    intro u n hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hu rfl
  | cons x xs ih =>
    apply recur
    intro t ht
    obtain ⟨z,w,rfl,hz,hw⟩ := ht
    apply Eval_Fun
    intro u n hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [sum_sizes]
    exact applyArg (call ih rfl (variableEval hw rfl))
      (Eval_NUM_ADD _ _ _ _ n (Eval_strlen _ _ x (variableEval hz rfl)) (variableEval hu rfl))

/- HOL4: (APP_LIST_TYPE STRING_TYPE ⟶ PAIR_TYPE (APP_LIST_ANN_TYPE STRING_TYPE) NUM) make_app_list_ann make_app_list_ann_v -/
theorem make_app_list_ann_v_thm :
    Arrow (APP_LIST_TYPE STRING_TYPE) (PAIR_TYPE (APP_LIST_ANN_TYPE STRING_TYPE) NUM)
      mlstring.make_app_list_ann make_app_list_ann_v := by
  intro p
  induction p with
  | Nil =>
    apply recur
    intro t ht
    have eq := ht
    rw [APP_LIST_TYPE] at eq
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [make_app_list_ann]
    exact pairEval (oneCon rfl (variableEval (show APP_LIST_TYPE STRING_TYPE .Nil _ from rfl) rfl) (fun z hz => ⟨z,rfl,hz⟩)) (Eval_Val_NUM _ 0)
  | List xs =>
    apply recur
    intro t ht
    have eq := ht
    obtain ⟨z,rfl,hz⟩ := eq
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (applyArg (call (sum_sizes_v_thm xs) rfl (variableEval hz rfl)) (Eval_Val_NUM _ 0)) ?_
    intro w hw
    rw [make_app_list_ann]
    refine branch (Eval_NUM_LESS _ _ _ _ 2048 (variableEval hw rfl) (Eval_Val_NUM _ 2048)) ?_ ?_
    · intro _
      exact pairEval (oneCon rfl (variableEval ht rfl) (fun i hi => ⟨i,rfl,hi⟩)) (variableEval hw rfl)
    · intro _
      exact pairEval (oneCon rfl (variableEval hz rfl) (fun i hi => ⟨i,rfl,hi⟩)) (variableEval hw rfl)
  | Append l r il ir =>
    apply recur
    intro t ht
    have eq := ht
    obtain ⟨z,w,rfl,hz,hw⟩ := eq
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call il rfl (variableEval hz rfl)) ?_
    rintro _ ⟨u,v,rfl,hu,hv⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call ir rfl (variableEval hw rfl)) ?_
    rintro _ ⟨i,j,rfl,hi,hj⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (Eval_NUM_ADD _ _ _ _ _ (variableEval hv rfl) (variableEval hj rfl)) ?_
    intro k hk
    rw [make_app_list_ann]
    refine branch (Eval_NUM_LESS _ _ _ _ 2048 (variableEval hk rfl) (Eval_Val_NUM _ 2048)) ?_ ?_
    · intro _
      exact pairEval (oneCon rfl (variableEval ht rfl) (fun b hb => ⟨b,rfl,hb⟩)) (variableEval hk rfl)
    · intro _
      exact pairEval (conTwo rfl (variableEval hu rfl) (variableEval hi rfl)
        (fun a b ha hb => ⟨a,b,rfl,ha,hb⟩)) (variableEval hk rfl)

/- HOL4: (APP_LIST_ANN_TYPE STRING_TYPE ⟶ APP_LIST_TYPE STRING_TYPE) shrink shrink_v -/
theorem shrink_v_thm :
    Arrow (APP_LIST_ANN_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) mlstring.shrink shrink_v := by
  intro p
  induction p with
  | BigList xs =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact listPart rfl (variableEval hz rfl)
  | BigAppend l r il ir =>
    apply recur
    intro t ht
    obtain ⟨z,w,rfl,hz,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact joinParts rfl (call il rfl (variableEval hz rfl)) (call ir rfl (variableEval hw rfl))
  | Small x =>
    apply recur
    intro t ht
    obtain ⟨z,rfl,hz⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact listPart rfl (consEval rfl (Eval_concat _ _ _
      (call (appendStrings x) rfl (variableEval hz rfl))) (nilEval STRING_TYPE rfl))

/- HOL4: (APP_LIST_TYPE STRING_TYPE ⟶ APP_LIST_TYPE STRING_TYPE) str_app_list_opt str_app_list_opt_v -/
theorem str_app_list_opt_v_thm :
    Arrow (APP_LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)
      mlstring.str_app_list_opt str_app_list_opt_v := by
  apply closure
  intro x t ht
  refine bindEval (call (make_app_list_ann_v_thm x) rfl (variableEval ht rfl)) ?_
  rintro _ ⟨z,w,rfl,hz,_⟩
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact call (shrink_v_thm _) rfl (variableEval hz rfl)

/- HOL4: ∀ls lv out. APP_LIST_TYPE STRING_TYPE ls lv ⇒
   app (p:'ffi ffi_proj) print_app_list_aux_v [lv]
     (STDIO fs) (POSTv v. &UNIT_TYPE () v * STDIO (add_stdout fs (concat (append ls)))) -/
theorem print_app_list_aux_spec (p : ffi_proj φ) (fs : IO_fs) : ∀ ls lv (_out : β),
    APP_LIST_TYPE STRING_TYPE ls lv →
    app p print_app_list_aux_v [lv] (STDIO fs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (STDIO (add_stdout fs (mlstring.concat (misc.append ls))))) := by
  intro ls
  induction ls generalizing fs with
  | Nil =>
    intro u _ hu
    rw [APP_LIST_TYPE] at hu
    subst u
    apply hRec
    refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
    intro s i k hs hi
    have hf := hi.choose_spec.choose_spec.2.2.2
    have eq : add_stdout fs (mlstring.concat (misc.append .Nil)) = fs := add_stdout_nil _ hf
    rw [eq]
    exact hPure (Eval_Val_UNIT _) _ _ _ hs hi
  | List xs =>
    rintro _ out ⟨z,rfl,hz⟩
    apply hRec
    refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [show misc.append (.List xs) = xs by simp [misc.append,misc.append_aux]]
    exact hCall1 ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
      (print_list_spec p xs z fs () hz)
  | Append l r il ir =>
    rintro _ out ⟨z,w,rfl,hz,hw⟩
    apply hRec
    refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
    by_cases hf : STD_streams fs
    case neg => exact fun _ _ _ _ hi => False.elim (hf hi.choose_spec.choose_spec.2.2.2)
    obtain ⟨o,ho⟩ := STD_streams_stdout fs hf
    rw [_root_.Aux.PD_concat_append_Append, concat_append, add_stdout, ← add_stdo_o _ _ fs o _ _ ho]
    refine hThen (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
      (il fs z out hz)) ?_
    intro _ _
    exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) (ir _ w out hw)

/- HOL4: ∀ls lv out. APP_LIST_TYPE STRING_TYPE ls lv ⇒
   app (p:'ffi ffi_proj) print_app_list_v [lv]
     (STDIO fs) (POSTv v. &UNIT_TYPE () v * STDIO (add_stdout fs (concat (append ls)))) -/
theorem print_app_list_spec (p : ffi_proj φ) (fs : IO_fs) : ∀ ls lv (_out : β),
    APP_LIST_TYPE STRING_TYPE ls lv →
    app p print_app_list_v [lv] (STDIO fs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (STDIO (add_stdout fs (mlstring.concat (misc.append ls))))) := by
  intro ls lv out h
  apply hRec
  refine hBind (hPure (call (str_app_list_opt_v_thm ls) rfl (variableEval h rfl))) ?_
  intro u hu
  rw [← str_app_list_opt_thm ls]
  exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (print_app_list_aux_spec p fs _ u out hu)

/- HOL4: INT i iv ⇒
   app (p:'ffi ffi_proj) ^(fetch_v "print_int" (get_ml_prog_state())) [iv]
     (STDIO fs) (POSTv v. &UNIT_TYPE () v * STDIO (add_stdout fs (toString i))) -/
theorem print_int_spec (p : ffi_proj φ) (fs : IO_fs) (i : Int) (iv : v) :
    INT i iv →
    app p print_int_v [iv] (STDIO fs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (STDIO (add_stdout fs (mlint.toString i)))) := by
  intro h
  apply hRec
  refine hBind (hPure (Eval_Arrow INT STRING_TYPE mlint.toString _ _ _ i
    (longEval _root_.Aux.M6PartB.integerArrow rfl) (variableEval h rfl))) ?_
  intro u hu
  exact hCall1 ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
    (print_spec p fs u _ hu)

/- HOL4: ∀pp lv out. PP_DATA_TYPE pp lv ⇒
   app (p:'ffi ffi_proj) ^(fetch_v "print_pp" (get_ml_prog_state())) [lv]
     (STDIO fs) (POSTv v. &UNIT_TYPE () v * STDIO (add_stdout fs (concat (append (pp_contents pp))))) -/
theorem print_pp_spec (p : ffi_proj φ) (fs : IO_fs) : ∀ pp lv (_out : β),
    PP_DATA_TYPE pp lv →
    app p print_pp_v [lv] (STDIO fs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (STDIO (add_stdout fs (mlstring.concat (misc.append (mlprettyprinter.pp_contents pp)))))) := by
  intro pp lv out h
  have hp : Arrow PP_DATA_TYPE (APP_LIST_TYPE STRING_TYPE) mlprettyprinter.pp_contents pp_contents_v := by
    apply closure
    rintro ⟨b,l⟩ _ ⟨_,_,rfl,_,hl⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hl rfl
  apply hRec
  refine hBind (hPure (Eval_Arrow _ _ _ _ _ _ pp (longEval hp rfl) (variableEval h rfl))) ?_
  intro u hu
  exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (print_app_list_spec p fs _ u out hu)

open _root_.Aux.Programs in
/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) basis basisProg_env_9 (basisProg_st_0 (ffi,po)) -/
theorem basis_Decls_thm (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } basis basisProg_env_9
      (basisProg_st_0 (ffi, po)) := by
  have h932 := declNext (AstProg.Decls_ast_prog ffi po) (astSexpDecls _)
  have hp : Decls (merge_env AstSexpProg_env_53 init_env) (basisProg_st (ffi,po)) [dec_933]
      (write (mlit "print") TextIO_print_v empty_env) (basisProg_st (ffi,po)) := by
    refine (Decls_Dlet ..).mpr ⟨?_,TextIO_print_v,⟨rfl,0,0,?_⟩,rfl⟩
    · rw [evaluateProps.no_ptr_eq]; trivial
    · rw [evaluate.evaluate_def.2.2.2.2.2.2.1,longLookup]
      rfl
  have h933 : Decls init_env { init_state ffi with ptr_eq_oracle := po }
      ((AstProg.ast_prog ++ [dec_932]) ++ [dec_933]) basisProg_env (basisProg_st (ffi,po)) :=
    declNext h932 hp
  let outer := merge_env basisProg_env init_env
  have h934 := declNext (d := dec_934) (declStart outer (basisProg_st (ffi,po)))
    (declRec (by simp [MAP,ALL_DISTINCT]))
  have h935 : Decls outer (basisProg_st (ffi,po)) [dec_934,dec_935] basisProg_env_1
      (basisProg_st_0 (ffi,po)) := by
    have step : Decls (merge_env basisProg_env_0 outer) (basisProg_st (ffi,po))
        [dec_935] (match dec_935 with
                    | .Dtype _ tds => write_tdefs 40 tds empty_env
                    | _ => empty_env) (basisProg_st_0 (ffi,po)) := by
      unfold dec_935
      refine (Decls_Dtype ..).mpr ⟨?_,rfl,rfl⟩
      simp [EVERY,check_dup_ctors,ALL_DISTINCT,FOLDR]
      repeat' first | constructor | (intro h; cases h)
    exact declNext h934 step
  have h936 := declNext (d := dec_936) h935 (declRec (by simp [MAP,ALL_DISTINCT]))
  have h937 := declNext (d := dec_937) h936 (declRec (by simp [MAP,ALL_DISTINCT]))
  have h938 := declNext (d := dec_938) h937 declFun
  have h939 := declNext (d := dec_939) h938 (declRec (by simp [MAP,ALL_DISTINCT]))
  have h940 := declNext (d := dec_940)
    (declStart (merge_env basisProg_env_5 outer) (basisProg_st_0 (ffi,po)))
    (declRec (by simp [MAP,ALL_DISTINCT]))
  have loc : Decls outer (basisProg_st (ffi,po)) [dec_941] basisProg_env_6 (basisProg_st_0 (ffi,po)) :=
    Decls_Dlocal _ _ _ _ _ _ _ _ h939 h940
  have h941 := declNext h933 loc
  have h942 := declNext (d := dec_942) h941 (declRec (by simp [MAP,ALL_DISTINCT]))
  have h943 := declNext (d := dec_943) h942 (declRec (by simp [MAP,ALL_DISTINCT]))
  exact h943

end SpecificationTheorems

end basisProg

