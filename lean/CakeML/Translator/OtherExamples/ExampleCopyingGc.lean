-- Translation of CakeML `translator/other-examples/example_copying_gcScript.sml` (milestone 7).
import CakeML.Translator.OtherExamples.Auxiliary.CopyingGcModel
import CakeML.Aux.M7PartB.Eval
import CakeML.Translator.StdPrelude

noncomputable section
open Classical
namespace example_copying_gc
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open copying_gc_model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (t_'a_v : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some a => Conv (some (TypeStamp (mlit "Some") 2 1)) [t_'a_v a]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, v => v = (Conv (some (TypeStamp (mlit "None") 2 0)) [])
  | some x_1_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Some") 2 1)) [v1_1])) ∧ (a x_1_x2_1_ v1_1)
/- HOL4: (∀t_'a_v n. COPYING_GC_MODEL_HEAP_ADDRESS_v t_'a_v (H_ADDR n) = Conv (SOME (TypeStamp «H_addr» 3 0)) [NUM_v n]) ∧
  ∀t_'a_v a. COPYING_GC_MODEL_HEAP_ADDRESS_v t_'a_v (H_DATA a) = Conv (SOME (TypeStamp «H_data» 3 1)) [t_'a_v a] -/
def COPYING_GC_MODEL_HEAP_ADDRESS_v (t_'a_v : α → v) : heap_address α → v
  | .H_ADDR n => Conv (some (TypeStamp (mlit "H_addr") 3 0)) [NUM_v n]
  | .H_DATA a => Conv (some (TypeStamp (mlit "H_data") 3 1)) [t_'a_v a]
/- HOL4: (∀a x_1_x1_1_ v.
     COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a (H_ADDR x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «H_addr» 3 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀a x_2_x2_1_ v.
    COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a (H_DATA x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «H_data» 3 1)) [v1_1] ∧ a x_2_x2_1_ v1_1 -/
def COPYING_GC_MODEL_HEAP_ADDRESS_TYPE (a : α → v → Prop) : heap_address α → v → Prop
  | .H_ADDR x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "H_addr") 3 0)) [v2_1])) ∧ (NUM x_1_x1_1_ v2_1)
  | .H_DATA x_2_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "H_data") 3 1)) [v1_1])) ∧ (a x_2_x2_1_ v1_1)
/- HOL4: (∀t_'a_v t_'b_v. COPYING_GC_MODEL_HEAP_ELEMENT_v t_'a_v t_'b_v H_EMP = Conv (SOME (TypeStamp «H_emp» 4 0)) []) ∧
  (∀t_'a_v t_'b_v n.
     COPYING_GC_MODEL_HEAP_ELEMENT_v t_'a_v t_'b_v (H_REF n) = Conv (SOME (TypeStamp «H_ref» 4 1)) [NUM_v n]) ∧
  ∀t_'a_v t_'b_v p.
    COPYING_GC_MODEL_HEAP_ELEMENT_v t_'a_v t_'b_v (H_BLOCK p) =
    Conv (SOME (TypeStamp «H_block» 4 2))
      [PAIR_v (LIST_v (COPYING_GC_MODEL_HEAP_ADDRESS_v t_'a_v)) (PAIR_v NUM_v t_'b_v) p] -/
def COPYING_GC_MODEL_HEAP_ELEMENT_v (t_'a_v : α → v) (t_'b_v : β → v) : heap_element α β → v
  | .H_EMP => Conv (some (TypeStamp (mlit "H_emp") 4 0)) []
  | .H_REF n => Conv (some (TypeStamp (mlit "H_ref") 4 1)) [NUM_v n]
  | .H_BLOCK p => Conv (some (TypeStamp (mlit "H_block") 4 2)) [PAIR_v (LIST_v (COPYING_GC_MODEL_HEAP_ADDRESS_v t_'a_v)) (PAIR_v NUM_v t_'b_v) p]
/- HOL4: (∀a b v. COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b H_EMP v ⇔ v = Conv (SOME (TypeStamp «H_emp» 4 0)) []) ∧
  (∀a b x_1_x2_1_ v.
     COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b (H_REF x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «H_ref» 4 1)) [v2_1] ∧ NUM x_1_x2_1_ v2_1) ∧
  ∀a b x_2_x3_1_ v.
    COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b (H_BLOCK x_2_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «H_block» 4 2)) [v1_1] ∧
      PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b) x_2_x3_1_ v1_1 -/
def COPYING_GC_MODEL_HEAP_ELEMENT_TYPE (a : α → v → Prop) (b : β → v → Prop) : heap_element α β → v → Prop
  | .H_EMP, v => v = (Conv (some (TypeStamp (mlit "H_emp") 4 0)) [])
  | .H_REF x_1_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "H_ref") 4 1)) [v2_1])) ∧ (NUM x_1_x2_1_ v2_1)
  | .H_BLOCK x_2_x3_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "H_block") 4 2)) [v1_1])) ∧ (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b) x_2_x3_1_ v1_1)
/- HOL4: example_copying_gc_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def example_copying_gc_env : sem_env v :=
  write_cons (mlit "Some") (1, TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0, TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: example_copying_gc_env_0 =
  write_cons «H_data» (1,TypeStamp «H_data» 3 1) (write_cons «H_addr» (1,TypeStamp «H_addr» 3 0) example_copying_gc_env) -/
def example_copying_gc_env_0 : sem_env v :=
  write_cons (mlit "H_data") (1, TypeStamp (mlit "H_data") 3 1) (write_cons (mlit "H_addr") (1, TypeStamp (mlit "H_addr") 3 0) example_copying_gc_env)
/- HOL4: example_copying_gc_env_1 =
  write_cons «H_block» (1,TypeStamp «H_block» 4 2)
    (write_cons «H_ref» (1,TypeStamp «H_ref» 4 1)
       (write_cons «H_emp» (0,TypeStamp «H_emp» 4 0) example_copying_gc_env_0)) -/
def example_copying_gc_env_1 : sem_env v :=
  write_cons (mlit "H_block") (1, TypeStamp (mlit "H_block") 4 2) (write_cons (mlit "H_ref") (1, TypeStamp (mlit "H_ref") 4 1) (write_cons (mlit "H_emp") (0, TypeStamp (mlit "H_emp") 4 0) example_copying_gc_env_0))
/- HOL4: getblock_v =
  Closure (merge_env example_copying_gc_env_1 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «H_emp»)) [],Var (Short «v3»));
           (Pcon (SOME (Short «H_ref»)) [Pvar «v1»],Var (Short «v3»));
           (Pcon (SOME (Short «H_block»)) [Pvar «v2»],Var (Short «v2»))])) -/
def getblock_v : v :=
  Closure (merge_env example_copying_gc_env_1 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "H_emp"))) [], ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "H_ref"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "H_block"))) [ast.Pvar (mlit "v2")], ast.Var (Short (mlit "v2")))]))
/- HOL4: example_copying_gc_env_2 = write «getblock» getblock_v example_copying_gc_env_1 -/
def example_copying_gc_env_2 : sem_env v :=
  write (mlit "getblock") getblock_v example_copying_gc_env_1
/- HOL4: update_v =
  Closure (merge_env example_copying_gc_env_2 init_env) «v3»
    (Fun «v4»
       (Fun «v2»
          (Fun «v1»
             (If (App Equality [Var (Short «v3»); Var (Short «v1»)]) (Var (Short «v4»))
                (App Opapp [Var (Short «v2»); Var (Short «v1»)]))))) -/
def update_v : v :=
  Closure (merge_env example_copying_gc_env_2 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v4"))) (ast.App ast.Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))))
/- HOL4: example_copying_gc_env_3 = write «update» update_v example_copying_gc_env_2 -/
def example_copying_gc_env_3 : sem_env v :=
  write (mlit "update") update_v example_copying_gc_env_2
/- HOL4: rel_move_v =
  Closure (merge_env example_copying_gc_env_3 init_env) «v27»
    (Mat (Var (Short «v27»))
       [(Pcon NONE [Pvar «v26»; Pvar «v25»],
         Mat (Var (Short «v25»))
           [(Pcon NONE [Pvar «v24»; Pvar «v23»],
             Mat (Var (Short «v23»))
               [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                 Mat (Var (Short «v21»))
                   [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                     Mat (Var (Short «v19»))
                       [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                         Mat (Var (Short «v17»))
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Mat
                               (Con NONE
                                  [Var (Short «v24»);
                                   Con NONE
                                     [Var (Short «v22»);
                                      Con NONE
                                        [Var (Short «v20»);
                                         Con NONE [Var (Short «v18»); Con NONE [Var (Short «v16»); Var (Short «v15»)]]]]])
                               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                 Mat (Var (Short «v13»))
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v26»))
                                       [(Pcon (SOME (Short «H_addr»)) [Pvar «v9»],
                                         Mat (App Opapp [Var (Short «v12»); Var (Short «v9»)])
                                           [(Pcon (SOME (Short «H_emp»)) [],
                                             Con NONE
                                               [Con (SOME (Short «H_addr»)) [Var (Short «v14»)];
                                                Con NONE [Var (Short «v14»); Var (Short «v12»)]]);
                                            (Pcon (SOME (Short «H_ref»)) [Pvar «v1»],
                                             Con NONE
                                               [Con (SOME (Short «H_addr»)) [Var (Short «v1»)];
                                                Con NONE [Var (Short «v14»); Var (Short «v12»)]]);
                                            (Pcon (SOME (Short «H_block»)) [Pvar «v8»],
                                             Mat (Var (Short «v8»))
                                               [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                                 Mat (Var (Short «v6»))
                                                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                     Let (SOME «v3»)
                                                       (App Opapp
                                                          [App Opapp
                                                             [App Opapp [Var (Short «update»); Var (Short «v9»)];
                                                              Con (SOME (Short «H_ref»)) [Var (Short «v14»)]];
                                                           Var (Short «v12»)])
                                                       (Let (SOME «v2»)
                                                          (App Opapp
                                                             [App Opapp
                                                                [App Opapp [Var (Short «update»); Var (Short «v14»)];
                                                                 Con (SOME (Short «H_block»))
                                                                   [Con NONE
                                                                      [Var (Short «v7»);
                                                                       Con NONE [Var (Short «v5»); Var (Short «v4»)]]]];
                                                              Var (Short «v3»)])
                                                          (Con NONE
                                                             [Con (SOME (Short «H_addr»)) [Var (Short «v14»)];
                                                              Con NONE
                                                                [App (Arith Add IntT)
                                                                   [App (Arith Add IntT)
                                                                      [Var (Short «v14»); Var (Short «v5»)];
                                                                    Lit (IntLit 1)]; Var (Short «v2»)]])))])])]);
                                        (Pcon (SOME (Short «H_data»)) [Pvar «v10»],
                                         Con NONE
                                           [Con (SOME (Short «H_data»)) [Var (Short «v10»)];
                                            Con NONE [Var (Short «v14»); Var (Short «v12»)]])])])])])])])])])]) -/
def rel_move_v : v :=
  Closure (merge_env example_copying_gc_env_3 init_env) (mlit "v27") (ast.Mat (ast.Var (Short (mlit "v27"))) [(ast.Pcon none [ast.Pvar (mlit "v26"), ast.Pvar (mlit "v25")], ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon none [ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23")], ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon none [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Con none [ast.Var (Short (mlit "v24")), ast.Con none [ast.Var (Short (mlit "v22")), ast.Con none [ast.Var (Short (mlit "v20")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15"))]]]]]) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon none [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v26"))) [(ast.Pcon (some (Short (mlit "H_addr"))) [ast.Pvar (mlit "v9")], ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v9"))]) [(ast.Pcon (some (Short (mlit "H_emp"))) [], ast.Con none [ast.Con (some (Short (mlit "H_addr"))) [ast.Var (Short (mlit "v14"))], ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v12"))]]), (ast.Pcon (some (Short (mlit "H_ref"))) [ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "H_addr"))) [ast.Var (Short (mlit "v1"))], ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v12"))]]), (ast.Pcon (some (Short (mlit "H_block"))) [ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "H_ref"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v12"))]) (ast.Let (some (mlit "v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "v14"))], ast.Con (some (Short (mlit "H_block"))) [ast.Con none [ast.Var (Short (mlit "v7")), ast.Con none [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]]], ast.Var (Short (mlit "v3"))]) (ast.Con none [ast.Con (some (Short (mlit "H_addr"))) [ast.Var (Short (mlit "v14"))], ast.Con none [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v2"))]])))])])]), (ast.Pcon (some (Short (mlit "H_data"))) [ast.Pvar (mlit "v10")], ast.Con none [ast.Con (some (Short (mlit "H_data"))) [ast.Var (Short (mlit "v10"))], ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v12"))]])])])])])])])])])])
/- HOL4: example_copying_gc_env_4 = write «rel_move» rel_move_v example_copying_gc_env_3 -/
def example_copying_gc_env_4 : sem_env v :=
  write (mlit "rel_move") rel_move_v example_copying_gc_env_3
/- HOL4: rel_move_list_v =
  Recclosure (merge_env example_copying_gc_env_4 init_env)
    [(«rel_move_list»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon NONE [Pvar «v34»; Pvar «v33»],
          Mat (Var (Short «v33»))
            [(Pcon NONE [Pvar «v32»; Pvar «v31»],
              Mat (Var (Short «v31»))
                [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                  Mat (Var (Short «v29»))
                    [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                      Mat (Var (Short «v27»))
                        [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                          Mat (Var (Short «v25»))
                            [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                              Mat
                                (Con NONE
                                   [Var (Short «v32»);
                                    Con NONE
                                      [Var (Short «v30»);
                                       Con NONE
                                         [Var (Short «v28»);
                                          Con NONE [Var (Short «v26»); Con NONE [Var (Short «v24»); Var (Short «v23»)]]]]])
                                [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                  Mat (Var (Short «v21»))
                                    [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                      Mat (Var (Short «v19»))
                                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                          Mat (Var (Short «v17»))
                                            [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                              Mat (Var (Short «v15»))
                                                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                  Mat (Var (Short «v34»))
                                                    [(Pcon (SOME (Short «[]»)) [],
                                                      Con NONE
                                                        [Con (SOME (Short «[]»)) [];
                                                         Con NONE [Var (Short «v22»); Var (Short «v20»)]]);
                                                     (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                                                      Let (SOME «v10»)
                                                        (App Opapp
                                                           [Var (Short «rel_move»);
                                                            Con NONE
                                                              [Var (Short «v12»);
                                                               Con NONE
                                                                 [Var (Short «v22»);
                                                                  Con NONE
                                                                    [Var (Short «v20»);
                                                                     Con NONE
                                                                       [Var (Short «v18»);
                                                                        Con NONE
                                                                          [Var (Short «v16»);
                                                                           Con NONE
                                                                             [Var (Short «v14»); Var (Short «v13»)]]]]]]])
                                                        (Mat (Var (Short «v10»))
                                                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                                             Mat (Var (Short «v8»))
                                                               [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                                                 Let (SOME «v5»)
                                                                   (App Opapp
                                                                      [Var (Short «rel_move_list»);
                                                                       Con NONE
                                                                         [Var (Short «v11»);
                                                                          Con NONE
                                                                            [Var (Short «v7»);
                                                                             Con NONE
                                                                               [Var (Short «v6»);
                                                                                Con NONE
                                                                                  [Var (Short «v18»);
                                                                                   Con NONE
                                                                                     [Var (Short «v16»);
                                                                                      Con NONE
                                                                                        [Var (Short «v14»);
                                                                                         Var (Short «v13»)]]]]]]])
                                                                   (Mat (Var (Short «v5»))
                                                                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                                        Mat (Var (Short «v3»))
                                                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                                            Con NONE
                                                                              [Con (SOME (Short «::»))
                                                                                 [Var (Short «v9»); Var (Short «v4»)];
                                                                               Con NONE
                                                                                 [Var (Short «v2»); Var (Short «v1»)]])])]))])]))])])])])])])])])])])])])]
    «rel_move_list» -/
def rel_move_list_v : v :=
  Recclosure (merge_env example_copying_gc_env_4 init_env) [((mlit "rel_move_list"), (mlit "v35"), ast.Mat (ast.Var (Short (mlit "v35"))) [(ast.Pcon none [ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33")], ast.Mat (ast.Var (Short (mlit "v33"))) [(ast.Pcon none [ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.Mat (ast.Var (Short (mlit "v31"))) [(ast.Pcon none [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29")], ast.Mat (ast.Var (Short (mlit "v29"))) [(ast.Pcon none [ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27")], ast.Mat (ast.Var (Short (mlit "v27"))) [(ast.Pcon none [ast.Pvar (mlit "v26"), ast.Pvar (mlit "v25")], ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon none [ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23")], ast.Mat (ast.Con none [ast.Var (Short (mlit "v32")), ast.Con none [ast.Var (Short (mlit "v30")), ast.Con none [ast.Var (Short (mlit "v28")), ast.Con none [ast.Var (Short (mlit "v26")), ast.Con none [ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v23"))]]]]]) [(ast.Pcon none [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v34"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.Con (some (Short (mlit "[]"))) [], ast.Con none [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v20"))]]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Let (some (mlit "v10")) (ast.App ast.Opapp [ast.Var (Short (mlit "rel_move")), ast.Con none [ast.Var (Short (mlit "v12")), ast.Con none [ast.Var (Short (mlit "v22")), ast.Con none [ast.Var (Short (mlit "v20")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v16")), ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Let (some (mlit "v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "rel_move_list")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v7")), ast.Con none [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v16")), ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v4"))], ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])]))])]))])])])])])])])])])])])])] (mlit "rel_move_list")
/- HOL4: example_copying_gc_env_5 = write «rel_move_list» rel_move_list_v example_copying_gc_env_4 -/
def example_copying_gc_env_5 : sem_env v :=
  write (mlit "rel_move_list") rel_move_list_v example_copying_gc_env_4
/- HOL4: rel_gc_step_v =
  Closure (merge_env example_copying_gc_env_5 init_env) «v26»
    (Fun «v25»
       (Mat (Var (Short «v25»))
          [(Pcon NONE [Pvar «v24»; Pvar «v23»],
            Mat (Var (Short «v23»))
              [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                Mat (Var (Short «v21»))
                  [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                    Mat (Var (Short «v19»))
                      [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                        Mat (Var (Short «v17»))
                          [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                            Mat (Var (Short «v15»))
                              [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                Let (SOME «v12»)
                                  (App Opapp
                                     [App Opapp [Var (Short «getblock»); Var (Short «v26»)];
                                      App Opapp [Var (Short «v20»); Var (Short «v24»)]])
                                  (Mat (Var (Short «v12»))
                                     [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                       Mat (Var (Short «v10»))
                                         [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                           Let (SOME «v7»)
                                             (App Opapp
                                                [Var (Short «rel_move_list»);
                                                 Con NONE
                                                   [Var (Short «v11»);
                                                    Con NONE
                                                      [Var (Short «v22»);
                                                       Con NONE
                                                         [Var (Short «v20»);
                                                          Con NONE
                                                            [Var (Short «v18»);
                                                             Con NONE
                                                               [Var (Short «v16»);
                                                                Con NONE [Var (Short «v14»); Var (Short «v13»)]]]]]]])
                                             (Mat (Var (Short «v7»))
                                                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                  Mat (Var (Short «v5»))
                                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                      Let (SOME «v2»)
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp [Var (Short «update»); Var (Short «v24»)];
                                                               Con (SOME (Short «H_block»))
                                                                 [Con NONE
                                                                    [Var (Short «v6»);
                                                                     Con NONE [Var (Short «v9»); Var (Short «v8»)]]]];
                                                            Var (Short «v3»)])
                                                        (Let (SOME «v1»)
                                                           (App (Arith Add IntT)
                                                              [App (Arith Add IntT)
                                                                 [Var (Short «v24»); Var (Short «v9»)]; Lit (IntLit 1)])
                                                           (Con NONE
                                                              [Var (Short «v1»);
                                                               Con NONE [Var (Short «v4»); Var (Short «v2»)]])))])]))])]))])])])])])])) -/
def rel_gc_step_v : v :=
  Closure (merge_env example_copying_gc_env_5 init_env) (mlit "v26") (ast.Fun (mlit "v25") (ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon none [ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23")], ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon none [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Let (some (mlit "v12")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "getblock")), ast.Var (Short (mlit "v26"))], ast.App ast.Opapp [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v24"))]]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Let (some (mlit "v7")) (ast.App ast.Opapp [ast.Var (Short (mlit "rel_move_list")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v22")), ast.Con none [ast.Var (Short (mlit "v20")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v16")), ast.Con none [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "v24"))], ast.Con (some (Short (mlit "H_block"))) [ast.Con none [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]]], ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v9"))], ast.Lit (ast.IntLit 1)]) (ast.Con none [ast.Var (Short (mlit "v1")), ast.Con none [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]])))])]))])]))])])])])])]))
/- HOL4: example_copying_gc_env_6 = write «rel_gc_step» rel_gc_step_v example_copying_gc_env_5 -/
def example_copying_gc_env_6 : sem_env v :=
  write (mlit "rel_gc_step") rel_gc_step_v example_copying_gc_env_5
/- HOL4: rel_gc_loop_v =
  Recclosure (merge_env example_copying_gc_env_6 init_env)
    [(«rel_gc_loop»,«v22»,
      Fun «v21»
        (Mat (Var (Short «v21»))
           [(Pcon NONE [Pvar «v20»; Pvar «v19»],
             Mat (Var (Short «v19»))
               [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                 Mat (Var (Short «v17»))
                   [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                     Mat (Var (Short «v15»))
                       [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                         Mat (Var (Short «v13»))
                           [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                             Mat (Var (Short «v11»))
                               [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                 If (App (Test Equal IntT) [Var (Short «v20»); Var (Short «v18»)])
                                   (Con NONE [Var (Short «v20»); Var (Short «v16»)])
                                   (If
                                      (App (Arith Not BoolT)
                                         [Log Andalso
                                            (App (Test (Compare Lt) IntT) [Var (Short «v20»); Var (Short «v18»)])
                                            (App (Test (Compare Leq) IntT) [Var (Short «v18»); Var (Short «v12»)])])
                                      (Con NONE [Var (Short «v20»); Var (Short «v16»)])
                                      (Let (SOME «v8»)
                                         (App Opapp
                                            [App Opapp [Var (Short «rel_gc_step»); Var (Short «v22»)];
                                             Con NONE
                                               [Var (Short «v20»);
                                                Con NONE
                                                  [Var (Short «v18»);
                                                   Con NONE
                                                     [Var (Short «v16»);
                                                      Con NONE
                                                        [Var (Short «v14»);
                                                         Con NONE
                                                           [Var (Short «v12»);
                                                            Con NONE [Var (Short «v10»); Var (Short «v9»)]]]]]]])
                                         (Mat (Var (Short «v8»))
                                            [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                              Mat (Var (Short «v6»))
                                                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                  Let (SOME «v3»)
                                                    (App Opapp
                                                       [App Opapp [Var (Short «rel_gc_loop»); Var (Short «v22»)];
                                                        Con NONE
                                                          [Var (Short «v7»);
                                                           Con NONE
                                                             [Var (Short «v5»);
                                                              Con NONE
                                                                [Var (Short «v4»);
                                                                 Con NONE
                                                                   [Var (Short «v14»);
                                                                    Con NONE
                                                                      [Var (Short «v12»);
                                                                       Con NONE [Var (Short «v10»); Var (Short «v9»)]]]]]]])
                                                    (Mat (Var (Short «v3»))
                                                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                         Con NONE [Var (Short «v2»); Var (Short «v1»)])]))])]))))])])])])])]))]
    «rel_gc_loop» -/
def rel_gc_loop_v : v :=
  Recclosure (merge_env example_copying_gc_env_6 init_env) [((mlit "rel_gc_loop"), (mlit "v22"), ast.Fun (mlit "v21") (ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon none [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon none [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v18"))]) (ast.Con none [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v16"))]) (ast.If (ast.App (ast.Arith ast.Not ast.BoolT) [ast.Log ast.Andalso (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v18"))]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v12"))])]) (ast.Con none [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v16"))]) (ast.Let (some (mlit "v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "rel_gc_step")), ast.Var (Short (mlit "v22"))], ast.Con none [ast.Var (Short (mlit "v20")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v16")), ast.Con none [ast.Var (Short (mlit "v14")), ast.Con none [ast.Var (Short (mlit "v12")), ast.Con none [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "rel_gc_loop")), ast.Var (Short (mlit "v22"))], ast.Con none [ast.Var (Short (mlit "v7")), ast.Con none [ast.Var (Short (mlit "v5")), ast.Con none [ast.Var (Short (mlit "v4")), ast.Con none [ast.Var (Short (mlit "v14")), ast.Con none [ast.Var (Short (mlit "v12")), ast.Con none [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))])]))))])])])])])]))] (mlit "rel_gc_loop")
/- HOL4: example_copying_gc_env_7 = write «rel_gc_loop» rel_gc_loop_v example_copying_gc_env_6 -/
def example_copying_gc_env_7 : sem_env v :=
  write (mlit "rel_gc_loop") rel_gc_loop_v example_copying_gc_env_6
/- HOL4: range_v =
  Closure (merge_env example_copying_gc_env_7 init_env) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            Log Andalso (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v3»)])
              (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v1»)]))])) -/
def range_v : v :=
  Closure (merge_env example_copying_gc_env_7 init_env) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log ast.Andalso (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]))]))
/- HOL4: example_copying_gc_env_8 = write «range» range_v example_copying_gc_env_7 -/
def example_copying_gc_env_8 : sem_env v :=
  write (mlit "range") range_v example_copying_gc_env_7
/- HOL4: cut_v =
  Closure (merge_env example_copying_gc_env_8 init_env) «v5»
    (Fun «v4»
       (Mat (Var (Short «v5»))
          [(Pcon NONE [Pvar «v3»; Pvar «v2»],
            Fun «v1»
              (If
                 (App Opapp
                    [App Opapp [Var (Short «range»); Con NONE [Var (Short «v3»); Var (Short «v2»)]]; Var (Short «v1»)])
                 (App Opapp [Var (Short «v4»); Var (Short «v1»)]) (Con (SOME (Short «H_emp»)) [])))])) -/
def cut_v : v :=
  Closure (merge_env example_copying_gc_env_8 init_env) (mlit "v5") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Fun (mlit "v1") (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "range")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "H_emp"))) [])))]))
/- HOL4: example_copying_gc_env_9 = write «cut» cut_v example_copying_gc_env_8 -/
def example_copying_gc_env_9 : sem_env v :=
  write (mlit "cut") cut_v example_copying_gc_env_8
/- HOL4: rel_gc_v =
  Closure (merge_env example_copying_gc_env_9 init_env) «v28»
    (Fun «v27»
       (Mat (Var (Short «v27»))
          [(Pcon NONE [Pvar «v26»; Pvar «v25»],
            Mat (Var (Short «v25»))
              [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                Mat (Var (Short «v23»))
                  [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                    Mat (Var (Short «v21»))
                      [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                        Mat (Var (Short «v19»))
                          [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                            Let (SOME «v16»)
                              (Con NONE
                                 [Var (Short «v26»);
                                  Con NONE [Var (Short «v24»); Con NONE [Var (Short «v22»); Var (Short «v20»)]]])
                              (Mat (Var (Short «v16»))
                                 [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                   Mat (Var (Short «v14»))
                                     [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                       Mat (Var (Short «v12»))
                                         [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                           Let (SOME «v9»)
                                             (App Opapp
                                                [Var (Short «rel_move_list»);
                                                 Con NONE
                                                   [Var (Short «v18»);
                                                    Con NONE
                                                      [Var (Short «v11»);
                                                       Con NONE
                                                         [Var (Short «v17»);
                                                          Con NONE
                                                            [Var (Short «v11»);
                                                             Con NONE
                                                               [Var (Short «v10»);
                                                                Con NONE [Var (Short «v15»); Var (Short «v13»)]]]]]]])
                                             (Mat (Var (Short «v9»))
                                                [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                  Mat (Var (Short «v7»))
                                                    [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                      Let (SOME «v4»)
                                                        (App Opapp
                                                           [App Opapp [Var (Short «rel_gc_loop»); Var (Short «v28»)];
                                                            Con NONE
                                                              [Var (Short «v11»);
                                                               Con NONE
                                                                 [Var (Short «v6»);
                                                                  Con NONE
                                                                    [Var (Short «v5»);
                                                                     Con NONE
                                                                       [Var (Short «v11»);
                                                                        Con NONE
                                                                          [Var (Short «v10»);
                                                                           Con NONE
                                                                             [Var (Short «v15»); Var (Short «v13»)]]]]]]])
                                                        (Mat (Var (Short «v4»))
                                                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                             Let (SOME «v1»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «cut»);
                                                                      Con NONE [Var (Short «v11»); Var (Short «v3»)]];
                                                                   Var (Short «v2»)])
                                                               (Con NONE
                                                                  [Var (Short «v11»);
                                                                   Con NONE
                                                                     [Var (Short «v3»);
                                                                      Con NONE
                                                                        [Var (Short «v10»);
                                                                         Con NONE
                                                                           [Var (Short «v15»);
                                                                            Con NONE
                                                                              [Var (Short «v13»);
                                                                               Con NONE
                                                                                 [Var (Short «v8»); Var (Short «v1»)]]]]]]))]))])]))])])]))])])])])])) -/
def rel_gc_v : v :=
  Closure (merge_env example_copying_gc_env_9 init_env) (mlit "v28") (ast.Fun (mlit "v27") (ast.Mat (ast.Var (Short (mlit "v27"))) [(ast.Pcon none [ast.Pvar (mlit "v26"), ast.Pvar (mlit "v25")], ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon none [ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23")], ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon none [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Let (some (mlit "v16")) (ast.Con none [ast.Var (Short (mlit "v26")), ast.Con none [ast.Var (Short (mlit "v24")), ast.Con none [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v20"))]]]) (ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon none [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon none [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12")], ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Let (some (mlit "v9")) (ast.App ast.Opapp [ast.Var (Short (mlit "rel_move_list")), ast.Con none [ast.Var (Short (mlit "v18")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v17")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v10")), ast.Con none [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v13"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Let (some (mlit "v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "rel_gc_loop")), ast.Var (Short (mlit "v28"))], ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v5")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v10")), ast.Con none [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v13"))]]]]]]]) (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "cut")), ast.Con none [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v2"))]) (ast.Con none [ast.Var (Short (mlit "v11")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Con none [ast.Var (Short (mlit "v10")), ast.Con none [ast.Var (Short (mlit "v15")), ast.Con none [ast.Var (Short (mlit "v13")), ast.Con none [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v1"))]]]]]]))]))])]))])])]))])])])])]))
/- HOL4: example_copying_gc_env_10 = write «rel_gc» rel_gc_v example_copying_gc_env_9 -/
def example_copying_gc_env_10 : sem_env v :=
  write (mlit "rel_gc") rel_gc_v example_copying_gc_env_9
/- HOL4: ∀ffi po.
    example_copying_gc_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_copying_gc_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_copying_gc_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_copying_gc_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_copying_gc_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_copying_gc_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_update_code : ast.exp
  temp_rel_move_code : ast.exp
  temp_rel_gc_step_code : ast.exp
  temp_rel_gc_code : ast.exp
  temp_range_code : ast.exp
  temp_getblock_code : ast.exp
  temp_cut_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_copying_gc$@temp____update_code____ : exp -/
def temp_update_code : ast.exp := temporaryCode.temp_update_code
/- HOL4: example_copying_gc$@temp____rel_move_code____ : exp -/
def temp_rel_move_code : ast.exp := temporaryCode.temp_rel_move_code
/- HOL4: example_copying_gc$@temp____rel_gc_step_code____ : exp -/
def temp_rel_gc_step_code : ast.exp := temporaryCode.temp_rel_gc_step_code
/- HOL4: example_copying_gc$@temp____rel_gc_code____ : exp -/
def temp_rel_gc_code : ast.exp := temporaryCode.temp_rel_gc_code
/- HOL4: example_copying_gc$@temp____range_code____ : exp -/
def temp_range_code : ast.exp := temporaryCode.temp_range_code
/- HOL4: example_copying_gc$@temp____getblock_code____ : exp -/
def temp_getblock_code : ast.exp := temporaryCode.temp_getblock_code
/- HOL4: example_copying_gc$@temp____cut_code____ : exp -/
def temp_cut_code : ast.exp := temporaryCode.temp_cut_code

/- HOL4: rel_gc_loop z y =
     case y of (i,j,m,b,e,b2,e2) =>
       if i = j then (i,m)
       else if ¬(i < j ∧ j ≤ e) then (i,m)
       else
         let (i,j,m) = rel_gc_step z (i,j,m,b,e,b2,e2) in
         let (i,m) = rel_gc_loop z (i,j,m,b,e,b2,e2) in
           (i,m) -/
theorem rel_gc_loop_thm {α β γ δ ε : Type} (z : List (heap_address α) × Nat × β)
    (y : Nat × Nat × (Nat → heap_element α β) × γ × Nat × δ × ε) :
    rel_gc_loop z y =
      match y with
      | (i, j, m, b, e, b2, e2) =>
        if i = j then (i, m)
        else if ¬ (i < j ∧ j ≤ e) then (i, m)
        else
          let (i, j, m) := rel_gc_step z (i, j, m, b, e, b2, e2)
          let (i, m) := rel_gc_loop z (i, j, m, b, e, b2, e2)
          (i, m) := by
  rcases y with ⟨i,j,m,b,e,d,k⟩
  rw [rel_gc_loop]
  by_cases h : i = j
  · simp [h]
  by_cases g : ¬ (i < j ∧ j ≤ e)
  · simp only [if_neg h,dif_pos g,if_pos g]
  · simp only [if_neg h,dif_neg g,if_neg g]

/- HOL4: EqualityType a ⊢
  (a ⟶ b ⟶ (a ⟶ b) ⟶ a ⟶ b) UPDATE update_v -/
theorem update_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a →
    Arrow a (Arrow b (Arrow (Arrow a b) (Arrow a b))) UPDATE update_v := by
  intro he
  apply Aux.M7PartB.closure
  intro x u hx
  apply Eval_Fun
  intro w y hy
  apply Eval_Fun
  intro g f hf
  apply Eval_Fun
  intro t z hz
  refine Eval_If _ _ _ _ True True True (x = z) b y (f z)
    ⟨fun _ => Eval_Equality _ _ _ a x z
      ⟨Aux.M7PartB.readVar hx ?_, Aux.M7PartB.readVar hz ?_⟩ he,
     fun _ => Aux.M7PartB.readVar hy ?_,
     fun _ => Eval_Arrow _ _ f _ _ _ z (Aux.M7PartB.readVar hf ?_) (Aux.M7PartB.readVar hz ?_)⟩
    ⟨trivial,fun _ => trivial,fun _ => trivial⟩
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (PAIR_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)
   (PAIR_TYPE NUM (PAIR_TYPE (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c) (PAIR_TYPE d (PAIR_TYPE e (PAIR_TYPE f g))))) ⟶
 PAIR_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a) (PAIR_TYPE NUM (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c)))
  rel_move rel_move_v -/
open Aux.M7PartB
set_option maxHeartbeats 10000000
theorem rel_move_v_thm {α β γ δ ε ζ η : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) (f : ζ → v → Prop) (g : η → v → Prop) :
    Arrow
      (PAIR_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)
        (PAIR_TYPE NUM (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))
          (PAIR_TYPE d (PAIR_TYPE e (PAIR_TYPE f g))))))
      (PAIR_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)
        (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))))
      rel_move rel_move_v := by
  apply closure
  rintro ⟨x,j,m,B,E,D,L⟩ w hw
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vx z1 hvx hz1
  refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vj z2 hvj hz2
  refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vm z3 hvm hz3
  refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vb z4 hvb hz4
  refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ve z5 hve hz5
  refine pairMatch (readVar hz5 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vd vl hvd hvl
  refine pairMatch (pair (readVar hvj ?_) (pair (readVar hvm ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))))) (by apply litNe; decide) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro uj t1 huj ht1
  refine pairMatch (readVar ht1 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro um t2 hum ht2
  have h0 : nsLookup (merge_env example_copying_gc_env_3 init_env).c (Short (mlit "H_addr")) =
      some (1,TypeStamp (mlit "H_addr") 3 0) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  have h1 : nsLookup (merge_env example_copying_gc_env_3 init_env).c (Short (mlit "H_data")) =
      some (1,TypeStamp (mlit "H_data") 3 1) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  have h2 : nsLookup (merge_env example_copying_gc_env_3 init_env).c (Short (mlit "H_emp")) =
      some (0,TypeStamp (mlit "H_emp") 4 0) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  have h3 : nsLookup (merge_env example_copying_gc_env_3 init_env).c (Short (mlit "H_ref")) =
      some (1,TypeStamp (mlit "H_ref") 4 1) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  have h4 : nsLookup (merge_env example_copying_gc_env_3 init_env).c (Short (mlit "H_block")) =
      some (1,TypeStamp (mlit "H_block") 4 2) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  refine Aux.M5PartA.matEval (readVar hvx ?_) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro z hz st
  cases x
  case' H_DATA x => obtain ⟨u,rfl,hu⟩ := hz
  case' H_ADDR x => obtain ⟨u,rfl,hu⟩ := hz
  all_goals
    constructor
    · simp [MAP,can_pmatch_all,pmatch,pmatch_list,write,h0,h1,h2,h3,h4,same_type,same_ctor,LENGTH]
    apply Exists.intro
    apply Exists.intro
    constructor
    case right =>
      intro clk
      simp +decide [evaluate.evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,litEq,
        pmatch,pmatch_list,write,h0,h1,h2,h3,h4,same_type,same_ctor,LENGTH]
      rfl
  · rw [rel_move]
    refine Aux.M5PartA.matEval (Eval_Arrow _ _ m _ _ _ x (readVar hum ?_) (readVar hu ?_)) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro q hq st'
    cases eq : m x
    case' H_BLOCK p =>
      rw [eq] at hq
      obtain ⟨v,rfl,hv⟩ := hq
    case' H_REF i =>
      rw [eq] at hq
      obtain ⟨v,rfl,hv⟩ := hq
    case' H_EMP =>
      rw [eq,COPYING_GC_MODEL_HEAP_ELEMENT_TYPE] at hq
      subst q
    all_goals
      constructor
      · simp [MAP,can_pmatch_all,pmatch,pmatch_list,write,h0,h1,h2,h3,h4,same_type,same_ctor,LENGTH]
      apply Exists.intro
      apply Exists.intro
      constructor
      case right =>
        intro clk
        simp +decide [evaluate.evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,litEq,
          pmatch,pmatch_list,write,h0,h1,h2,h3,h4,same_type,same_ctor,LENGTH]
        rfl
    · refine (pair (con1 (t := TypeStamp (mlit "H_addr") 3 0) (readVar huj ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) (pair (readVar huj ?_) (readVar hum ?_)))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · refine (pair (con1 (t := TypeStamp (mlit "H_addr") 3 0) (readVar hv ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) (pair (readVar huj ?_) (readVar hum ?_)))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · rcases p with ⟨xs,n,y⟩
      refine pairMatch (readVar hv ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vs tv hvs htv
      refine pairMatch (readVar htv ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vn vy hvn hvy
      have upd := update_v_thm NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c)
        (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
      refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ m
        (Eval_Arrow _ _ _ _ _ _ (H_REF j)
          (Eval_Arrow _ _ UPDATE _ _ _ x (readVar upd ?_) (readVar hu ?_))
          (con1 (t := TypeStamp (mlit "H_ref") 4 1) (readVar huj ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)))
        (readVar hum ?_)) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro u1 hu1
      refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ (UPDATE x (H_REF j) m)
        (Eval_Arrow _ _ _ _ _ _ (H_BLOCK (xs,n,y))
          (Eval_Arrow _ _ UPDATE _ _ _ j (readVar upd ?_) (readVar huj ?_))
          (con1 (t := TypeStamp (mlit "H_block") 4 2)
            (pair (readVar hvs ?_) (pair (readVar hvn ?_) (readVar hvy ?_))) ?_ (fun _ g => ⟨_,rfl,g⟩))) (readVar hu1 ?_)) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro u2 hu2
      refine (pair (con1 (t := TypeStamp (mlit "H_addr") 3 0) (readVar huj ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) (pair (Eval_NUM_ADD _ _ _ (j+n) 1 (Eval_NUM_ADD _ _ _ j n (readVar huj ?_) (readVar hvn ?_)) (Eval_Val_NUM _ 1)) (readVar hu2 ?_)))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · rw [rel_move]
    refine (pair (con1 (t := TypeStamp (mlit "H_data") 3 1) (readVar hu ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) (pair (readVar huj ?_) (readVar hum ?_)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
   (PAIR_TYPE NUM (PAIR_TYPE (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c) (PAIR_TYPE d (PAIR_TYPE e (PAIR_TYPE f g))))) ⟶
 PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
   (PAIR_TYPE NUM (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))) rel_move_list rel_move_list_v -/
theorem rel_move_list_v_thm {α β γ δ ε ζ η : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) (f : ζ → v → Prop) (g : η → v → Prop) :
    Arrow
      (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
        (PAIR_TYPE NUM (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))
          (PAIR_TYPE d (PAIR_TYPE e (PAIR_TYPE f g))))))
      (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
        (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))))
      rel_move_list rel_move_list_v := by
  apply unrestricted
  rintro ⟨xs,j,m,B,E,D,L⟩
  induction xs generalizing j m with
  | nil =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vx z1 hvx hz1
    refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vj z2 hvj hz2
    refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vm z3 hvm hz3
    refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vb z4 hvb hz4
    refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ve z5 hve hz5
    refine pairMatch (readVar hz5 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vd vl hvd hvl
    refine pairMatch (pair (readVar hvj ?_) (pair (readVar hvm ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))))) (by apply litNe; decide) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro uj t1 huj ht1
    refine pairMatch (readVar ht1 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro um t2 hum ht2
    refine pairMatch (readVar ht2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ub t3 hub ht3
    refine pairMatch (readVar ht3 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ue t4 hue ht4
    refine pairMatch (readVar ht4 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ud ul hud hul
    rw [rel_move_list]
    change LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a) [] vx at hvx
    rw [LIST_TYPE] at hvx
    subst vx
    refine nilCase ?_ ?_ ?_ (pair (nilList (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a) ?_) (pair (readVar huj ?_) (readVar hum ?_)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs ih =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vx z1 hvx hz1
    refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vj z2 hvj hz2
    refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vm z3 hvm hz3
    refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vb z4 hvb hz4
    refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ve z5 hve hz5
    refine pairMatch (readVar hz5 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro vd vl hvd hvl
    refine pairMatch (pair (readVar hvj ?_) (pair (readVar hvm ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))))) (by apply litNe; decide) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro uj t1 huj ht1
    refine pairMatch (readVar ht1 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro um t2 hum ht2
    refine pairMatch (readVar ht2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ub t3 hub ht3
    refine pairMatch (readVar ht3 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ue t4 hue ht4
    refine pairMatch (readVar ht4 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ud ul hud hul
    rw [rel_move_list]
    change LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a) (x::xs) vx at hvx
    obtain ⟨i,t,rfl,hi,ht⟩ := hvx
    refine consCase (x := i) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    let r := rel_move (x,j,m,B,E,D,L)
    refine Aux.M5PartA.letEval (Eval_Arrow _ _ rel_move _ _ _ (x,j,m,B,E,D,L)
      (readVar (rel_move_v_thm a b c d e f g) ?_)
      (pair (readVar hi ?_) (pair (readVar huj ?_) (pair (readVar hum ?_) (pair (readVar hub ?_) (pair (readVar hue ?_) (pair (readVar hud ?_) (readVar hul ?_)))))))) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro v1 hv1
    refine pairMatch (readVar hv1 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ax rest hax hrest
    refine pairMatch (readVar hrest ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro aj am haj ham
    let arg := (xs,r.2.1,r.2.2,B,E,D,L)
    refine Aux.M5PartA.letEval (Eval_Arrow _ _ rel_move_list _ _ _ arg
      (readVar (ih r.2.1 r.2.2) ?_)
      (Eval_Eq _ _ _ arg (pair (readVar ht ?_) (pair (readVar haj ?_) (pair (readVar ham ?_) (pair (readVar hub ?_) (pair (readVar hue ?_) (pair (readVar hud ?_) (readVar hul ?_))))))))) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro v2 hv2
    refine pairMatch (readVar hv2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro ys rest2 hys hrest2
    refine pairMatch (readVar hrest2 ?_) (by apply litNe; decide) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro bj bm hbj hbm
    refine (pair (consList (readVar hax ?_) (readVar hys ?_) ?_) (pair (readVar hbj ?_) (readVar hbm ?_)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE b)) (PAIR_TYPE NUM c) ⟶
 PAIR_TYPE NUM
   (PAIR_TYPE NUM
      (PAIR_TYPE NUM
         (PAIR_TYPE NUM
            (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))))) ⟶
 PAIR_TYPE NUM
   (PAIR_TYPE NUM
      (PAIR_TYPE NUM
         (PAIR_TYPE NUM
            (PAIR_TYPE NUM
               (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
                  (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c))))))) rel_gc rel_gc_v -/
end example_copying_gc

namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog copying_gc_model example_copying_gc
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem readBlock {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)
        (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b)))
      getBLOCK getblock_v := by
  apply Aux.M7PartB.closure
  intro z q hz
  apply Eval_Fun
  intro w x hw
  have h0 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_emp")) =
      some (0, TypeStamp (mlit "H_emp") 4 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_ref")) =
      some (1, TypeStamp (mlit "H_ref") 4 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h2 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_block")) =
      some (1, TypeStamp (mlit "H_block") 4 2) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | H_EMP =>
    rw [COPYING_GC_MODEL_HEAP_ELEMENT_TYPE] at hw
    subst w
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hz
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | H_REF i =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hz
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | H_BLOCK b' =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem gcRange : Arrow (PAIR_TYPE NUM NUM) (Arrow NUM BOOL) RANGE range_v := by
  apply Aux.M7PartB.closure
  rintro ⟨i,j⟩ w hw
  apply Eval_Fun
  intro u k hk
  refine Aux.M7PartB.pairMatch (Aux.M7PartB.readVar hw ?_) (by apply Aux.M7PartB.litNe; decide) ?_
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  intro l r hl hr
  refine Eval_And _ _ _ True True (i ≤ k) (k < j)
    ⟨fun _ => Eval_NUM_LESS_EQ _ _ _ i k (Aux.M7PartB.readVar hl ?_) (Aux.M7PartB.readVar hk ?_),
     fun _ => Eval_NUM_LESS _ _ _ k j (Aux.M7PartB.readVar hk ?_) (Aux.M7PartB.readVar hr ?_)⟩
    ⟨trivial,fun _ => trivial⟩
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem gcCut {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE NUM NUM)
      (Arrow (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
        (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))) CUT cut_v := by
  apply Aux.M7PartB.closure
  rintro ⟨i,j⟩ w hw
  apply Eval_Fun
  intro v' f hf
  refine Aux.M7PartB.pairMatch (Aux.M7PartB.readVar hw ?_) (by apply Aux.M7PartB.litNe; decide) ?_
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  intro l r hl hr
  apply Eval_Fun
  intro u k hk
  refine Eval_If _ _ _ _ True True True (RANGE (i,j) k)
    (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) (f k) H_EMP
    ⟨fun _ => Eval_Arrow _ _ _ _ _ _ k
      (Eval_Arrow _ _ RANGE _ _ _ (i,j) (Aux.M7PartB.readVar gcRange ?_)
        (Aux.M7PartB.pair (Aux.M7PartB.readVar hl ?_) (Aux.M7PartB.readVar hr ?_)))
      (Aux.M7PartB.readVar hk ?_),
     fun _ => Eval_Arrow _ _ f _ _ _ k (Aux.M7PartB.readVar hf ?_) (Aux.M7PartB.readVar hk ?_),
     fun _ => Aux.M7PartB.con0 (t := TypeStamp (mlit "H_emp") 4 0) ?_ rfl⟩
    ⟨trivial,fun _ => trivial,fun _ => trivial⟩
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem stepArrow {α β γ δ ε ζ : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) (f : ζ → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow
        (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
            (PAIR_TYPE c (PAIR_TYPE d (PAIR_TYPE e f))))))
        (PAIR_TYPE NUM (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)))))
      rel_gc_step rel_gc_step_v := by
  apply closure
  intro z vz hz
  apply Eval_Fun
  rintro w ⟨i,j,m,B,E,D,L⟩ hw
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vi z1 hvi hz1
  refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vj z2 hvj hz2
  refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vm z3 hvm hz3
  refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vb z4 hvb hz4
  refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ve z5 hve hz5
  refine pairMatch (readVar hz5 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vd vl hvd hvl
  rw [rel_gc_step]
  let r := getBLOCK z (m i)
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ (m i)
    (Eval_Arrow _ _ getBLOCK _ _ _ z (readVar (readBlock a b) ?_) (readVar hz ?_))
    (Eval_Arrow _ _ m _ _ _ i (readVar hvm ?_) (readVar hvi ?_))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro p hp
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vx rest hvx hrest
  refine pairMatch (readVar hrest ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vn vy hvn hvy
  let arg := (r.1,j,m,B,E,D,L)
  let s := rel_move_list arg
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ rel_move_list _ _ _ arg
    (readVar (rel_move_list_v_thm a a b c d e f) ?_)
    (pair (readVar hvx ?_) (pair (readVar hvj ?_) (pair (readVar hvm ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))))))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro q hq
  refine pairMatch (readVar hq ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vs rest2 hvs hrest2
  refine pairMatch (readVar hrest2 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro uj um huj hum
  have upd := update_v_thm NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)
    (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ s.2.2
    (Eval_Arrow _ _ _ _ _ _ (H_BLOCK (s.1,r.2.1,r.2.2))
      (Eval_Arrow _ _ UPDATE _ _ _ i (readVar upd ?_) (readVar hvi ?_))
      (con1 (t := TypeStamp (mlit "H_block") 4 2)
        (pair (readVar hvs ?_) (pair (readVar hvn ?_) (readVar hvy ?_))) ?_ (fun _ g => ⟨_,rfl,g⟩))) (readVar hum ?_)) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro mem hmem
  refine Aux.M5PartA.letEval (Eval_NUM_ADD _ _ _ (i+r.2.1) 1
    (Eval_NUM_ADD _ _ _ i r.2.1 (readVar hvi ?_) (readVar hvn ?_)) (Eval_Val_NUM _ 1)) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro u hu
  refine (pair (readVar hu ?_) (pair (readVar huj ?_) (readVar hmem ?_)))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem loopArrow {α β γ δ ε : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow
        (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
            (PAIR_TYPE c (PAIR_TYPE NUM (PAIR_TYPE d e))))))
        (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))))
      rel_gc_loop rel_gc_loop_v := by
  let Z := PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b)
  let M := Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)
  let A := PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE M (PAIR_TYPE c (PAIR_TYPE NUM (PAIR_TYPE d e)))))
  let T := PAIR_TYPE NUM M
  have go : ∀ k i j m B E D L, E - i < k →
      Arrow Z (Arrow (ml_translator.Eq A (i,j,m,B,E,D,L)) T) rel_gc_loop rel_gc_loop_v := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro i j m B E D L bound z
      apply recAt
      intro vz hz
      apply Eval_Fun
      rintro w _ ⟨rfl,hw⟩
      unfold A M at hw
      refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vi z1 hvi hz1
      refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vj z2 hvj hz2
      refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vm z3 hvm hz3
      refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vb z4 hvb hz4
      refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro ve z5 hve hz5
      refine pairMatch (readVar hz5 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro vd vl hvd hvl
      rw [rel_gc_loop]
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ i j (readVar hvi ?_) (readVar hvj ?_)) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro h
        rw [if_pos h]
        refine (pair (readVar hvi ?_) (readVar hvm ?_))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro h
      rw [if_neg h]
      refine Aux.M5PartA.ifBool (Eval_Bool_Not _ _ _ (Eval_And _ _ _ True True (i < j) (j ≤ E)
        ⟨fun _ => Eval_NUM_LESS _ _ _ i j (readVar hvi ?_) (readVar hvj ?_),
         fun _ => Eval_NUM_LESS_EQ _ _ _ j E (readVar hvj ?_) (readVar hve ?_)⟩
        ⟨trivial,fun _ => trivial⟩)) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro he
        rw [dif_pos he]
        refine (pair (readVar hvi ?_) (readVar hvm ?_))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro he
      rw [dif_neg he]
      let p := (i,j,m,B,E,D,L)
      let r := rel_gc_step z p
      refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ p
        (Eval_Arrow _ _ rel_gc_step _ _ _ z (readVar (stepArrow a b c NUM d e) ?_) (readVar hz ?_))
        (pair (readVar hvi ?_) (pair (readVar hvj ?_) (pair (readVar hvm ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))))))) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro u hu
      refine pairMatch (readVar hu ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro ui t1 hui ht1
      refine pairMatch (readVar ht1 ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro uj um huj hum
      have inc : i < r.1 := copying_gc_model.Aux.rel_gc_step_lt z i j m B E D L
      have recCall := ih r.1 r.2.1 r.2.2 B E D L (by omega)
      let p' := (r.1,r.2.1,r.2.2,B,E,D,L)
      refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ p'
        (Eval_Arrow _ _ rel_gc_loop _ _ _ z (readVar recCall ?_) (readVar hz ?_))
        (Eval_Eq _ _ A p' (pair (readVar hui ?_) (pair (readVar huj ?_) (pair (readVar hum ?_) (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_))))))))) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro t ht
      unfold T at ht
      refine pairMatch (readVar ht ?_) (by apply litNe; decide) ?_
      · repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro ti tm hti htm
      rw [show rel_gc_step z (i,j,m,B,E,D,L) = (r.1,r.2.1,r.2.2) from rfl]
      refine (pair (readVar hti ?_) (readVar htm ?_))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  have allInputs : ∀ p, Arrow Z (Arrow (ml_translator.Eq A p) T) rel_gc_loop rel_gc_loop_v := by
    rintro ⟨i,j,m,B,E,D,L⟩
    exact go _ i j m B E D L (Nat.lt_succ_self _)
  by_cases hn : Nonempty (Nat × Nat × (Nat → heap_element α β) × γ × Nat × δ × ε)
  · letI := hn
    apply mapArrow (collect (R := fun p => Arrow (ml_translator.Eq A p) T) allInputs)
    intro _ _ h
    exact unrestricted h
  · intro z
    apply recAt
    intro vz hz
    apply Eval_Fun
    intro w x hx
    exact False.elim (hn ⟨x⟩)

end Aux.M7PartB

namespace example_copying_gc
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog copying_gc_model Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
variable {α β φ : Type}
theorem rel_gc_v_thm {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE b)) (PAIR_TYPE NUM c))
      (Arrow
        (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
            (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c)))))))
        (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a))
            (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE b c)))))))))
      rel_gc rel_gc_v := by
  apply closure
  intro z vz hz
  apply Eval_Fun
  rintro w ⟨B,E,D,L,roots,m⟩ hw
  rw [rel_gc]
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vb z1 hvb hz1
  refine pairMatch (readVar hz1 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ve z2 hve hz2
  refine pairMatch (readVar hz2 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vd z3 hvd hz3
  refine pairMatch (readVar hz3 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vl z4 hvl hz4
  refine pairMatch (readVar hz4 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro vr vm hvr hvm
  refine Aux.M5PartA.letEval (pair (readVar hvb ?_) (pair (readVar hve ?_) (pair (readVar hvd ?_) (readVar hvl ?_)))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro p hp
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ub t1 hub ht1
  refine pairMatch (readVar ht1 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ue t2 hue ht2
  refine pairMatch (readVar ht2 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ud ul hud hul
  let q := (roots,D,m,D,L,B,E)
  let r := rel_move_list q
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ rel_move_list _ _ _ q
    (readVar (rel_move_list_v_thm a b c NUM NUM NUM NUM) ?_)
    (pair (readVar hvr ?_) (pair (readVar hud ?_) (pair (readVar hvm ?_) (pair (readVar hud ?_) (pair (readVar hul ?_) (pair (readVar hub ?_) (readVar hue ?_)))))))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro t ht
  refine pairMatch (readVar ht ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro ur t3 hur ht3
  refine pairMatch (readVar ht3 ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro uj um huj hum
  let arg := (D,r.2.1,r.2.2,D,L,B,E)
  let s := rel_gc_loop z arg
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ arg
    (Eval_Arrow _ _ rel_gc_loop _ _ _ z (readVar (loopArrow b c NUM NUM NUM) ?_) (readVar hz ?_))
    (pair (readVar hud ?_) (pair (readVar huj ?_) (pair (readVar hum ?_) (pair (readVar hud ?_) (pair (readVar hul ?_) (pair (readVar hub ?_) (readVar hue ?_)))))))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro u hu
  refine pairMatch (readVar hu ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro si sm hsi hsm
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ s.2
    (Eval_Arrow _ _ CUT _ _ _ (D,s.1) (readVar (gcCut b c) ?_) (pair (readVar hud ?_) (readVar hsi ?_)))
    (readVar hsm ?_)) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro v hv
  refine (pair (readVar hud ?_) (pair (readVar hsi ?_) (pair (readVar hul ?_) (pair (readVar hub ?_) (pair (readVar hue ?_) (pair (readVar hur ?_) (readVar hv ?_)))))))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b) ⟶
 PAIR_TYPE NUM
   (PAIR_TYPE NUM (PAIR_TYPE (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) (PAIR_TYPE c (PAIR_TYPE d (PAIR_TYPE e f))))) ⟶
 PAIR_TYPE NUM (PAIR_TYPE NUM (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))) rel_gc_step rel_gc_step_v -/
theorem rel_gc_step_v_thm {α β γ δ ε ζ : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) (f : ζ → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow
        (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
            (PAIR_TYPE c (PAIR_TYPE d (PAIR_TYPE e f))))))
        (PAIR_TYPE NUM (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)))))
      rel_gc_step rel_gc_step_v := by
  exact stepArrow a b c d e f

/- HOL4: (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b) ⟶
 PAIR_TYPE NUM
   (PAIR_TYPE NUM
      (PAIR_TYPE (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) (PAIR_TYPE c (PAIR_TYPE NUM (PAIR_TYPE d e))))) ⟶
 PAIR_TYPE NUM (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)) rel_gc_loop rel_gc_loop_v -/
theorem rel_gc_loop_v_thm {α β γ δ ε : Type} (a : α → v → Prop) (b : β → v → Prop)
    (c : γ → v → Prop) (d : δ → v → Prop) (e : ε → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow
        (PAIR_TYPE NUM (PAIR_TYPE NUM
          (PAIR_TYPE (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
            (PAIR_TYPE c (PAIR_TYPE NUM (PAIR_TYPE d e))))))
        (PAIR_TYPE NUM (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))))
      rel_gc_loop rel_gc_loop_v := by
  exact loopArrow a b c d e

/- HOL4: (PAIR_TYPE NUM NUM ⟶ NUM ⟶ BOOL) RANGE range_v -/
theorem range_v_thm : Arrow (PAIR_TYPE NUM NUM) (Arrow NUM BOOL) RANGE range_v := by
  apply Aux.M7PartB.closure
  rintro ⟨i,j⟩ w hw
  apply Eval_Fun
  intro u k hk
  refine Aux.M7PartB.pairMatch (Aux.M7PartB.readVar hw ?_) (by apply Aux.M7PartB.litNe; decide) ?_
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  intro l r hl hr
  refine Eval_And _ _ _ True True (i ≤ k) (k < j)
    ⟨fun _ => Eval_NUM_LESS_EQ _ _ _ i k (Aux.M7PartB.readVar hl ?_) (Aux.M7PartB.readVar hk ?_),
     fun _ => Eval_NUM_LESS _ _ _ k j (Aux.M7PartB.readVar hk ?_) (Aux.M7PartB.readVar hr ?_)⟩
    ⟨trivial,fun _ => trivial⟩
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b) ⟶
 COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b ⟶ PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
  getBLOCK getblock_v -/
theorem getblock_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b))
      (Arrow (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b)
        (PAIR_TYPE (LIST_TYPE (COPYING_GC_MODEL_HEAP_ADDRESS_TYPE a)) (PAIR_TYPE NUM b)))
      getBLOCK getblock_v := by
  apply Aux.M7PartB.closure
  intro z q hz
  apply Eval_Fun
  intro w x hw
  have h0 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_emp")) =
      some (0, TypeStamp (mlit "H_emp") 4 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_ref")) =
      some (1, TypeStamp (mlit "H_ref") 4 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h2 : nsLookup (merge_env example_copying_gc_env_1 init_env).c (Short (mlit "H_block")) =
      some (1, TypeStamp (mlit "H_block") 4 2) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | H_EMP =>
    rw [COPYING_GC_MODEL_HEAP_ELEMENT_TYPE] at hw
    subst w
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hz
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | H_REF i =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hz
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | H_BLOCK b' =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, h2, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (PAIR_TYPE NUM NUM ⟶ (NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) ⟶ NUM ⟶ COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) CUT
  cut_v -/
theorem cut_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE NUM NUM)
      (Arrow (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))
        (Arrow NUM (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b))) CUT cut_v := by
  apply Aux.M7PartB.closure
  rintro ⟨i,j⟩ w hw
  apply Eval_Fun
  intro v' f hf
  refine Aux.M7PartB.pairMatch (Aux.M7PartB.readVar hw ?_) (by apply Aux.M7PartB.litNe; decide) ?_
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  intro l r hl hr
  apply Eval_Fun
  intro u k hk
  refine Eval_If _ _ _ _ True True True (RANGE (i,j) k)
    (COPYING_GC_MODEL_HEAP_ELEMENT_TYPE a b) (f k) H_EMP
    ⟨fun _ => Eval_Arrow _ _ _ _ _ _ k
      (Eval_Arrow _ _ RANGE _ _ _ (i,j) (Aux.M7PartB.readVar range_v_thm ?_)
        (Aux.M7PartB.pair (Aux.M7PartB.readVar hl ?_) (Aux.M7PartB.readVar hr ?_)))
      (Aux.M7PartB.readVar hk ?_),
     fun _ => Eval_Arrow _ _ f _ _ _ k (Aux.M7PartB.readVar hf ?_) (Aux.M7PartB.readVar hk ?_),
     fun _ => Aux.M7PartB.con0 (t := TypeStamp (mlit "H_emp") 4 0) ?_ rfl⟩
    ⟨trivial,fun _ => trivial,fun _ => trivial⟩
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

end example_copying_gc

