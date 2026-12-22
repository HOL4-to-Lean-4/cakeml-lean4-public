-- Translation of CakeML `translator/other-examples/example_balanced_bstScript.sml` (milestone 7).
import CakeML.Translator.StdPrelude
import CakeML.Prelude.BalancedMap

noncomputable section
open Classical
namespace example_balanced_bst
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open balanced_map (Bin Tip)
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
/- HOL4: (∀t_'k_v t_'w_v. BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v Tip = Conv (SOME (TypeStamp «Tip» 3 0)) []) ∧
  ∀t_'k_v t_'w_v n k v b b0.
    BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v (Bin n k v b b0) =
    Conv (SOME (TypeStamp «Bin» 3 1))
      [NUM_v n; t_'k_v k; t_'w_v v; BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v b;
       BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v b0] -/
def BALANCED_MAP_BALANCED_MAP_v (t_'k_v : α → v) (t_'w_v : β → v) : balanced_map.balanced_map α β → v
  | .Tip => Conv (some (TypeStamp (mlit "Tip") 3 0)) []
  | .Bin n k v b b0 => Conv (some (TypeStamp (mlit "Bin") 3 1)) [NUM_v n, t_'k_v k, t_'w_v v, BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v b, BALANCED_MAP_BALANCED_MAP_v t_'k_v t_'w_v b0]
/- HOL4: (∀k w v. BALANCED_MAP_BALANCED_MAP_TYPE k w Tip v ⇔ v = Conv (SOME (TypeStamp «Tip» 3 0)) []) ∧
  ∀k w x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_ v.
    BALANCED_MAP_BALANCED_MAP_TYPE k w (Bin x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Bin» 3 1)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ NUM x_5_x2_1_ v1_1 ∧ k x_4_x2_2_ v1_2 ∧
      w x_3_x2_3_ v1_3 ∧ BALANCED_MAP_BALANCED_MAP_TYPE k w x_2_x2_4_ v1_4 ∧
      BALANCED_MAP_BALANCED_MAP_TYPE k w x_1_x2_5_ v1_5 -/
def BALANCED_MAP_BALANCED_MAP_TYPE (k : α → v → Prop) (w : β → v → Prop) : balanced_map.balanced_map α β → v → Prop
  | .Tip, v => v = (Conv (some (TypeStamp (mlit "Tip") 3 0)) [])
  | .Bin x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_, v => ∃ v1_1 v1_2 v1_3 v1_4 v1_5, (v = (Conv (some (TypeStamp (mlit "Bin") 3 1)) [v1_1, v1_2, v1_3, v1_4, v1_5])) ∧ ((NUM x_5_x2_1_ v1_1) ∧ ((k x_4_x2_2_ v1_2) ∧ ((w x_3_x2_3_ v1_3) ∧ ((BALANCED_MAP_BALANCED_MAP_TYPE k w x_2_x2_4_ v1_4) ∧ (BALANCED_MAP_BALANCED_MAP_TYPE k w x_1_x2_5_ v1_5)))))
/- HOL4: TERNARYCOMPARISONS_ORDERING_v Equal = Conv (SOME (TypeStamp «Equal» 4 1)) [] ∧
  TERNARYCOMPARISONS_ORDERING_v Greater = Conv (SOME (TypeStamp «Greater» 4 2)) [] ∧
  TERNARYCOMPARISONS_ORDERING_v Less = Conv (SOME (TypeStamp «Less» 4 0)) [] -/
def TERNARYCOMPARISONS_ORDERING_v : ordering → v
  | .EQUAL => Conv (some (TypeStamp (mlit "Equal") 4 1)) []
  | .GREATER => Conv (some (TypeStamp (mlit "Greater") 4 2)) []
  | .LESS => Conv (some (TypeStamp (mlit "Less") 4 0)) []
/- HOL4: (∀v. TERNARYCOMPARISONS_ORDERING_TYPE Less v ⇔ v = Conv (SOME (TypeStamp «Less» 4 0)) []) ∧
  (∀v. TERNARYCOMPARISONS_ORDERING_TYPE Equal v ⇔ v = Conv (SOME (TypeStamp «Equal» 4 1)) []) ∧
  ∀v. TERNARYCOMPARISONS_ORDERING_TYPE Greater v ⇔ v = Conv (SOME (TypeStamp «Greater» 4 2)) [] -/
def TERNARYCOMPARISONS_ORDERING_TYPE : ordering → v → Prop
  | .LESS, v => v = (Conv (some (TypeStamp (mlit "Less") 4 0)) [])
  | .EQUAL, v => v = (Conv (some (TypeStamp (mlit "Equal") 4 1)) [])
  | .GREATER, v => v = (Conv (some (TypeStamp (mlit "Greater") 4 2)) [])
/- HOL4: ratio_v, specified by the saved theorem NUM ratio ratio_v (which determines it) -/
def ratio_v : v := Litv (ast.IntLit (balanced_map.ratio : Nat))
/- HOL4: delta_v, specified by the saved theorem NUM delta delta_v (which determines it) -/
def delta_v : v := Litv (ast.IntLit (balanced_map.delta : Nat))
/- HOL4: ∀po. ratio_refs po = [] -/
def ratio_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ratioOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ratio_po (a constant without a saved equation) -/
def ratio_po := (Classical.choice (inferInstance : Nonempty ratioOracle)).fn
/- HOL4: ∀po. delta_refs po = [] -/
def delta_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure deltaOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: delta_po (a constant without a saved equation) -/
def delta_po := (Classical.choice (inferInstance : Nonempty deltaOracle)).fn
/- HOL4: example_balanced_bst_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def example_balanced_bst_env : sem_env v :=
  write_cons (mlit "Some") (1, TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0, TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: example_balanced_bst_env_0 =
  write_cons «Bin» (5,TypeStamp «Bin» 3 1) (write_cons «Tip» (0,TypeStamp «Tip» 3 0) example_balanced_bst_env) -/
def example_balanced_bst_env_0 : sem_env v :=
  write_cons (mlit "Bin") (5, TypeStamp (mlit "Bin") 3 1) (write_cons (mlit "Tip") (0, TypeStamp (mlit "Tip") 3 0) example_balanced_bst_env)
/- HOL4: example_balanced_bst_env_1 =
  write_cons «Greater» (0,TypeStamp «Greater» 4 2)
    (write_cons «Equal» (0,TypeStamp «Equal» 4 1)
       (write_cons «Less» (0,TypeStamp «Less» 4 0) example_balanced_bst_env_0)) -/
def example_balanced_bst_env_1 : sem_env v :=
  write_cons (mlit "Greater") (0, TypeStamp (mlit "Greater") 4 2) (write_cons (mlit "Equal") (0, TypeStamp (mlit "Equal") 4 1) (write_cons (mlit "Less") (0, TypeStamp (mlit "Less") 4 0) example_balanced_bst_env_0))
/- HOL4: lookup_v =
  Recclosure (merge_env example_balanced_bst_env_1 init_env)
    [(«lookup»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «lookup»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v2»)]);
                   (Pcon (SOME (Short «Equal»)) [],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «lookup»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v1»)])])])))] «lookup» -/
def lookup_v : v :=
  Recclosure (merge_env example_balanced_bst_env_1 init_env) [((mlit "lookup"), (mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "lookup")
/- HOL4: example_balanced_bst_env_2 = write «lookup» lookup_v example_balanced_bst_env_1 -/
def example_balanced_bst_env_2 : sem_env v :=
  write (mlit "lookup") lookup_v example_balanced_bst_env_1
/- HOL4: singleton_v =
  Closure (merge_env example_balanced_bst_env_2 init_env) «v1»
    (Fun «v2»
       (Con (SOME (Short «Bin»))
          [Lit (IntLit 1); Var (Short «v1»); Var (Short «v2»); Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []])) -/
def singleton_v : v :=
  Closure (merge_env example_balanced_bst_env_2 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]))
/- HOL4: example_balanced_bst_env_3 = write «singleton» singleton_v example_balanced_bst_env_2 -/
def example_balanced_bst_env_3 : sem_env v :=
  write (mlit "singleton") singleton_v example_balanced_bst_env_2
/- HOL4: example_balanced_bst_env_4 = write «ratio» ratio_v example_balanced_bst_env_3 -/
def example_balanced_bst_env_4 : sem_env v :=
  write (mlit "ratio") ratio_v example_balanced_bst_env_3
/- HOL4: size_v =
  Closure (merge_env example_balanced_bst_env_4 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def size_v : v :=
  Closure (merge_env example_balanced_bst_env_4 init_env) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v5")))])
/- HOL4: example_balanced_bst_env_5 = write «size» size_v example_balanced_bst_env_4 -/
def example_balanced_bst_env_5 : sem_env v :=
  write (mlit "size") size_v example_balanced_bst_env_4
/- HOL4: example_balanced_bst_env_6 = write «delta» delta_v example_balanced_bst_env_5 -/
def example_balanced_bst_env_6 : sem_env v :=
  write (mlit "delta") delta_v example_balanced_bst_env_5
/- HOL4: balancel_v =
  Closure (merge_env example_balanced_bst_env_6 init_env) «v41»
    (Fun «v42»
       (Fun «v43»
          (Fun «v44»
             (Mat (Var (Short «v43»))
                [(Pcon (SOME (Short «Tip»)) [],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                      Con (SOME (Short «Bin»))
                        [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v5»)]; Var (Short «v41»); Var (Short «v42»);
                         Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Bin»))
                           [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])]);
                 (Pcon (SOME (Short «Bin»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Mat (Var (Short «v37»))
                        [(Pcon (SOME (Short «Tip»)) [],
                          Mat (Var (Short «v36»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 2); Var (Short «v41»); Var (Short «v42»);
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»);
                                    Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Tip»)) []]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v9»); Var (Short «v8»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v39»); Var (Short «v38»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]])]);
                         (Pcon (SOME (Short «Bin»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                          Mat (Var (Short «v36»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v39»); Var (Short «v38»);
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                    Var (Short «v16»)];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                              If
                                (App (Test (Compare Lt) IntT)
                                   [Var (Short «v15»); App (Arith Mul IntT) [Var (Short «ratio»); Var (Short «v20»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v39»);
                                    Var (Short «v38»);
                                    Con (SOME (Short «Bin»))
                                      [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                       Var (Short «v16»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v15»)]; Var (Short «v41»);
                                       Var (Short «v42»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
                                          Var (Short «v11»)]; Con (SOME (Short «Tip»)) []]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v14»);
                                    Var (Short «v13»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)];
                                          App Opapp [Var (Short «size»); Var (Short «v12»)]]; Var (Short «v39»);
                                       Var (Short «v38»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                          Var (Short «v16»)]; Var (Short «v12»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [Lit (IntLit 1); App Opapp [Var (Short «size»); Var (Short «v11»)]];
                                       Var (Short «v41»); Var (Short «v42»); Var (Short «v11»);
                                       Con (SOME (Short «Tip»)) []]]))])]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                      If
                        (App (Test (Compare Gt) IntT)
                           [Var (Short «v40»); App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v35»)]])
                        (Mat (Var (Short «v37»))
                           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                            (Pcon (SOME (Short «Bin»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                             Mat (Var (Short «v36»))
                               [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                                (Pcon (SOME (Short «Bin»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                                 If
                                   (App (Test (Compare Lt) IntT)
                                      [Var (Short «v25»); App (Arith Mul IntT) [Var (Short «ratio»); Var (Short «v30»)]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v35»)];
                                             Var (Short «v25»)]; Var (Short «v41»); Var (Short «v42»);
                                          Var (Short «v36»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                                             Var (Short «v31»)]]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v24»); Var (Short «v23»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v30»)];
                                             App Opapp [Var (Short «size»); Var (Short «v22»)]]; Var (Short «v39»);
                                          Var (Short «v38»); Var (Short «v37»); Var (Short «v22»)];
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v35»)];
                                             App Opapp [Var (Short «size»); Var (Short «v21»)]]; Var (Short «v41»);
                                          Var (Short «v42»); Var (Short «v21»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                                             Var (Short «v31»)]]]))])])
                        (Con (SOME (Short «Bin»))
                           [App (Arith Add IntT)
                              [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                            Var (Short «v41»); Var (Short «v42»);
                            Con (SOME (Short «Bin»))
                              [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                               Var (Short «v36»)];
                            Con (SOME (Short «Bin»))
                              [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                               Var (Short «v31»)]]))])])))) -/
def balancel_v : v :=
  Closure (merge_env example_balanced_bst_env_6 init_env) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v20"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Tip"))) []]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Tip"))) []]]))])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) ast.IntT) [ast.Var (Short (mlit "v40")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v35"))]]) (ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v25")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v30"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v36")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v23")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v30"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v22"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v21"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v21")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: example_balanced_bst_env_7 = write «balancel» balancel_v example_balanced_bst_env_6 -/
def example_balanced_bst_env_7 : sem_env v :=
  write (mlit "balancel") balancel_v example_balanced_bst_env_6
/- HOL4: balancer_v =
  Closure (merge_env example_balanced_bst_env_7 init_env) «v41»
    (Fun «v42»
       (Fun «v43»
          (Fun «v44»
             (Mat (Var (Short «v43»))
                [(Pcon (SOME (Short «Tip»)) [],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                      Mat (Var (Short «v17»))
                        [(Pcon (SOME (Short «Tip»)) [],
                          Mat (Var (Short «v16»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 2); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                    Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v19»); Var (Short «v18»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                    Var (Short «v1»)]])]);
                         (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                          Mat (Var (Short «v16»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v14»); Var (Short «v13»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v19»); Var (Short «v18»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                              If
                                (App (Test (Compare Lt) IntT)
                                   [Var (Short «v15»); App (Arith Mul IntT) [Var (Short «ratio»); Var (Short «v10»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)]; Var (Short «v19»);
                                    Var (Short «v18»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v15»)]; Var (Short «v41»);
                                       Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
                                          Var (Short «v11»)]];
                                    Con (SOME (Short «Bin»))
                                      [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                       Var (Short «v6»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)]; Var (Short «v14»);
                                    Var (Short «v13»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [Lit (IntLit 1); App Opapp [Var (Short «size»); Var (Short «v12»)]];
                                       Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                       Var (Short «v12»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v10»)];
                                          App Opapp [Var (Short «size»); Var (Short «v11»)]]; Var (Short «v19»);
                                       Var (Short «v18»); Var (Short «v11»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                          Var (Short «v6»)]]]))])])]);
                 (Pcon (SOME (Short «Bin»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v41»); Var (Short «v42»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                            Var (Short «v36»)]; Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                      If
                        (App (Test (Compare Gt) IntT)
                           [Var (Short «v35»); App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v40»)]])
                        (Mat (Var (Short «v32»))
                           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                            (Pcon (SOME (Short «Bin»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                             Mat (Var (Short «v31»))
                               [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                                (Pcon (SOME (Short «Bin»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                                 If
                                   (App (Test (Compare Lt) IntT)
                                      [Var (Short «v30»); App (Arith Mul IntT) [Var (Short «ratio»); Var (Short «v25»)]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v34»); Var (Short «v33»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)];
                                             Var (Short «v30»)]; Var (Short «v41»); Var (Short «v42»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                             Var (Short «v36»)]; Var (Short «v32»)]; Var (Short «v31»)])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v29»); Var (Short «v28»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)];
                                             App Opapp [Var (Short «size»); Var (Short «v27»)]]; Var (Short «v41»);
                                          Var (Short «v42»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                             Var (Short «v36»)]; Var (Short «v27»)];
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v25»)];
                                             App Opapp [Var (Short «size»); Var (Short «v26»)]]; Var (Short «v34»);
                                          Var (Short «v33»); Var (Short «v26»); Var (Short «v31»)]]))])])
                        (Con (SOME (Short «Bin»))
                           [App (Arith Add IntT)
                              [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                            Var (Short «v41»); Var (Short «v42»);
                            Con (SOME (Short «Bin»))
                              [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                               Var (Short «v36»)];
                            Con (SOME (Short «Bin»))
                              [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                               Var (Short «v31»)]]))])])))) -/
def balancer_v : v :=
  Closure (merge_env example_balanced_bst_env_7 init_env) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v10"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v10"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]]))])])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) ast.IntT) [ast.Var (Short (mlit "v35")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v40"))]]) (ast.Mat (ast.Var (Short (mlit "v32"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v31"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v30")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v25"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v30"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v32"))], ast.Var (Short (mlit "v31"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v29")), ast.Var (Short (mlit "v28")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v27"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v27"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v25"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v26"))]], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v26")), ast.Var (Short (mlit "v31"))]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: example_balanced_bst_env_8 = write «balancer» balancer_v example_balanced_bst_env_7 -/
def example_balanced_bst_env_8 : sem_env v :=
  write (mlit "balancer") balancer_v example_balanced_bst_env_7
/- HOL4: insert_v =
  Recclosure (merge_env example_balanced_bst_env_8 init_env)
    [(«insert»,«v6»,
      Fun «v7»
        (Fun «v9»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «Tip»)) [],
                   App Opapp [App Opapp [Var (Short «singleton»); Var (Short «v7»)]; Var (Short «v9»)]);
                  (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                     [(Pcon (SOME (Short «Less»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v4»)]; Var (Short «v3»)];
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v6»)]; Var (Short «v7»)];
                                   Var (Short «v9»)]; Var (Short «v2»)]]; Var (Short «v1»)]);
                      (Pcon (SOME (Short «Equal»)) [],
                       Con (SOME (Short «Bin»))
                         [Var (Short «v5»); Var (Short «v7»); Var (Short «v9»); Var (Short «v2»); Var (Short «v1»)]);
                      (Pcon (SOME (Short «Greater»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                             Var (Short «v2»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v6»)]; Var (Short «v7»)];
                                Var (Short «v9»)]; Var (Short «v1»)]])])]))))] «insert» -/
def insert_v : v :=
  Recclosure (merge_env example_balanced_bst_env_8 init_env) [((mlit "insert"), (mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))]])])]))))] (mlit "insert")
/- HOL4: example_balanced_bst_env_9 = write «insert» insert_v example_balanced_bst_env_8 -/
def example_balanced_bst_env_9 : sem_env v :=
  write (mlit "insert") insert_v example_balanced_bst_env_8
/- HOL4: num_compare_v =
  Closure (merge_env example_balanced_bst_env_9 init_env) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Equal»)) [])
          (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Less»)) [])
             (Con (SOME (Short «Greater»)) [])))) -/
def num_compare_v : v :=
  Closure (merge_env example_balanced_bst_env_9 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Equal"))) []) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Less"))) []) (ast.Con (some (Short (mlit "Greater"))) []))))
/- HOL4: example_balanced_bst_env_10 = write «num_compare» num_compare_v example_balanced_bst_env_9 -/
def example_balanced_bst_env_10 : sem_env v :=
  write (mlit "num_compare") num_compare_v example_balanced_bst_env_9
/- HOL4: ∀ffi po.
    example_balanced_bst_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_balanced_bst_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_balanced_bst_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_balanced_bst_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_balanced_bst_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_balanced_bst_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_balanced_bst_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := ratio_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_balanced_bst_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := ratio_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_balanced_bst_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := delta_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_balanced_bst_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := delta_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_size_code : ast.exp
  temp_singleton_code : ast.exp
  temp_ratio_code : ast.exp
  temp_num_compare_code : ast.exp
  temp_delta_code : ast.exp
  temp_balancer_code : ast.exp
  temp_balancel_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_balanced_bst$@temp____size_code____ : exp -/
def temp_size_code : ast.exp := temporaryCode.temp_size_code
/- HOL4: example_balanced_bst$@temp____singleton_code____ : exp -/
def temp_singleton_code : ast.exp := temporaryCode.temp_singleton_code
/- HOL4: example_balanced_bst$@temp____ratio_code____ : exp -/
def temp_ratio_code : ast.exp := temporaryCode.temp_ratio_code
/- HOL4: example_balanced_bst$@temp____num_compare_code____ : exp -/
def temp_num_compare_code : ast.exp := temporaryCode.temp_num_compare_code
/- HOL4: example_balanced_bst$@temp____delta_code____ : exp -/
def temp_delta_code : ast.exp := temporaryCode.temp_delta_code
/- HOL4: example_balanced_bst$@temp____balancer_code____ : exp -/
def temp_balancer_code : ast.exp := temporaryCode.temp_balancer_code
/- HOL4: example_balanced_bst$@temp____balancel_code____ : exp -/
def temp_balancel_code : ast.exp := temporaryCode.temp_balancel_code

/- HOL4: (BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶ NUM) size size_v -/
theorem size_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b) NUM balanced_map.size size_v := by
  unfold size_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u t hu
  cases t <;> rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hu
  all_goals first | subst u | obtain ⟨i,j,k,l,m,rfl,hi,hj,hk⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env example_balanced_bst_env_4 init_env).c (Short (mlit "Tip")) =
          some (0, TypeStamp (mlit "Tip") 3 0) ∧
        nsLookup (merge_env example_balanced_bst_env_4 init_env).c (Short (mlit "Bin")) =
          some (5, TypeStamp (mlit "Bin") 3 1) := by
      unfold merge_env example_balanced_bst_env_4 example_balanced_bst_env_3 example_balanced_bst_env_2 example_balanced_bst_env_1 example_balanced_bst_env_0 example_balanced_bst_env
      simp only [write_cons,write]
      cases init_env.c
      simp +decide [empty_env,nsEmpty,nsAppend,nsSing,nsLookup,ALOOKUP,mlit]
    simp only [mlit] at look
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first | exact Eval_Val_NUM _ 0 | exact Eval_Var_Short _ _ hi _ _ (by cases (merge_env example_balanced_bst_env_4 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: (a ⟶ b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b) singleton singleton_v -/
theorem singleton_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (BALANCED_MAP_BALANCED_MAP_TYPE a b)) balanced_map.singleton singleton_v := by
  unfold singleton_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u x hx
  apply Eval_Fun
  intro w y hy
  let e := write (mlit "v2") w (write (mlit "v1") u (merge_env example_balanced_bst_env_2 init_env))
  have tip : ml_translator.Eval e (ast.Con (some (Short (mlit "Tip"))) [])
      (BALANCED_MAP_BALANCED_MAP_TYPE a b Tip) := by
    apply Eval_Con _ _ _ [] (TypeStamp (mlit "Tip") 3 0)
    refine ⟨?_,trivial,?_⟩
    · unfold e
      simp only [lookup_cons,write,merge_env,example_balanced_bst_env_2,example_balanced_bst_env_1,example_balanced_bst_env_0,example_balanced_bst_env,write_cons,empty_env]
      cases init_env.c
      simp +decide [LENGTH,nsAppend,nsLookup,nsEmpty,nsSing,ALOOKUP,mlit]
    · intro l h; cases l <;> simp [LIST_REL,BALANCED_MAP_BALANCED_MAP_TYPE] at *
  apply Eval_Con _ _ _ [(NUM 1,ast.Lit (IntLit 1)), (a x,ast.Var (Short (mlit "v1"))),
    (b y,ast.Var (Short (mlit "v2"))),
    (BALANCED_MAP_BALANCED_MAP_TYPE a b Tip,ast.Con (some (Short (mlit "Tip"))) []),
    (BALANCED_MAP_BALANCED_MAP_TYPE a b Tip,ast.Con (some (Short (mlit "Tip"))) [])]
    (TypeStamp (mlit "Bin") 3 1)
  refine ⟨?_,⟨Eval_Val_NUM _ 1,?_,?_,tip,tip,trivial⟩,?_⟩
  · simp only [lookup_cons,write,merge_env,example_balanced_bst_env_2,example_balanced_bst_env_1,example_balanced_bst_env_0,example_balanced_bst_env,write_cons,empty_env]
    cases init_env.c
    simp +decide [LENGTH,nsAppend,nsLookup,nsEmpty,nsSing,ALOOKUP,mlit]
  · dsimp only; rw [Eval_Var_SIMP, if_neg (by simp +decide [mlit]), Eval_Var_SIMP, if_pos rfl]; exact hx
  · dsimp only; rw [Eval_Var_SIMP, if_pos rfl]; exact hy
  · intro vs g
    cases vs
    · simp [LIST_REL] at g
    rename_i vs
    cases vs
    · simp [LIST_REL] at g
    rename_i vs
    cases vs
    · simp [LIST_REL] at g
    rename_i vs
    cases vs
    · simp [LIST_REL] at g
    rename_i vs
    cases vs
    · simp [LIST_REL] at g
    rename_i vs
    cases vs <;> simp [LIST_REL,balanced_map.singleton,BALANCED_MAP_BALANCED_MAP_TYPE] at g ⊢ <;> grind

/- HOL4: NUM ratio ratio_v -/
theorem ratio_v_thm : NUM balanced_map.ratio ratio_v := by
  rfl

/- HOL4: (NUM ⟶ NUM ⟶ TERNARYCOMPARISONS_ORDERING_TYPE) num_cmp num_compare_v -/
theorem num_compare_v_thm :
    Arrow NUM (Arrow NUM TERNARYCOMPARISONS_ORDERING_TYPE) HOL.num_cmp num_compare_v := by
  unfold num_compare_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u x hu
  apply Eval_Fun
  intro w y hw
  let e := write (mlit "v2") w (write (mlit "v1") u (merge_env example_balanced_bst_env_9 init_env))
  have hx : ml_translator.Eval e (ast.Var (Short (mlit "v1"))) (NUM x) := by
    unfold e
    rw [Eval_Var_SIMP, if_neg (by simp +decide [mlit]), Eval_Var_SIMP, if_pos rfl]
    exact hu
  have hy : ml_translator.Eval e (ast.Var (Short (mlit "v2"))) (NUM y) := by
    unfold e
    rw [Eval_Var_SIMP, if_pos rfl]
    exact hw
  unfold HOL.num_cmp HOL.num_compare
  apply Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ _ _ hx hy)
  all_goals intro h
  all_goals first
    | rw [if_pos h]; apply Eval_Con _ _ _ [] (TypeStamp (mlit "Equal") 4 1)
    | rw [if_neg h]
      apply Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ _ _ hx hy)
      all_goals intro lt
      all_goals first
        | rw [if_pos lt]; apply Eval_Con _ _ _ [] (TypeStamp (mlit "Less") 4 0)
        | rw [if_neg lt]; apply Eval_Con _ _ _ [] (TypeStamp (mlit "Greater") 4 2)
  all_goals
    refine ⟨?_,trivial,?_⟩
    · simp only [e,lookup_cons,write,merge_env,example_balanced_bst_env_9,example_balanced_bst_env_8,example_balanced_bst_env_7,example_balanced_bst_env_6,example_balanced_bst_env_5,example_balanced_bst_env_4,example_balanced_bst_env_3,example_balanced_bst_env_2,example_balanced_bst_env_1,example_balanced_bst_env_0,example_balanced_bst_env,write_cons,empty_env]
      cases init_env.c
      simp +decide [LENGTH,nsAppend,nsLookup,nsEmpty,nsSing,ALOOKUP,mlit]
    · intro l hl; cases l <;> simp [LIST_REL,TERNARYCOMPARISONS_ORDERING_TYPE] at *

/- HOL4: ((b ⟶ c ⟶ TERNARYCOMPARISONS_ORDERING_TYPE) ⟶ b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE c a ⟶ OPTION_TYPE a) lookup lookup_v -/
theorem lookup_v_thm {γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b (Arrow c TERNARYCOMPARISONS_ORDERING_TYPE))
      (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE c a) (OPTION_TYPE a)))
      balanced_map.lookup lookup_v := by
  let T := BALANCED_MAP_BALANCED_MAP_TYPE c a
  let C := Arrow b (Arrow c TERNARYCOMPARISONS_ORDERING_TYPE)
  let O := OPTION_TYPE a
  let E := merge_env example_balanced_bst_env_1 init_env
  let base := write (mlit "lookup") lookup_v E
  let body := match lookup_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ t))] _ => t
    | _ => ast.Var (Short (mlit "lookup"))
  let run := fun (t : balanced_map.balanced_map γ α) =>
    ∀ cmp x vc vx vt, C cmp vc → b x vx → T t vt →
      ml_translator.Eval (write (mlit "v8") vt (write (mlit "v7") vx (write (mlit "v6") vc base)))
        body (O (balanced_map.lookup cmp x t))
  have curry : ∀ R : balanced_map.balanced_map γ α → v → Prop,
      (∀ t cmp x vc vx vt, C cmp vc → b x vx → R t vt →
       ml_translator.Eval (write (mlit "v8") vt (write (mlit "v7") vx (write (mlit "v6") vc base)))
        body (O (balanced_map.lookup cmp x t))) →
      Arrow C (Arrow b (Arrow R O)) balanced_map.lookup lookup_v := by
    intro R f cmp vc hc rs po
    have ev : ml_translator.Eval (write (mlit "v6") vc base)
        (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") body))
        (Arrow b (Arrow R O) (balanced_map.lookup cmp)) := by
      apply Eval_Fun
      intro vx x hx
      apply Eval_Fun
      intro vt t ht
      exact f t cmp x vc vx vt hc hx ht
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,lookup_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ t, run t →
      Arrow C (Arrow b (Arrow (ml_translator.Eq T t) O)) balanced_map.lookup lookup_v := by
    intro t h
    apply curry
    rintro _ cmp x vc vx vt hc hx ⟨rfl,ht⟩
    exact h cmp x vc vx vt hc hx ht
  have h0 : nsLookup base.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 3 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 3 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup base.c (Short (mlit "Less")) = some (0,TypeStamp (mlit "Less") 4 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup base.c (Short (mlit "Equal")) = some (0,TypeStamp (mlit "Equal") 4 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup base.c (Short (mlit "Greater")) = some (0,TypeStamp (mlit "Greater") 4 2) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h5 : nsLookup base.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h6 : nsLookup base.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4
  suffices all : ∀ t, run t from curry T all
  intro t
  induction t with
  | Tip | Bin n y z l r ihl ihr =>
    intro cmp x vc vx vt hc hx ht
    unfold T at ht
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at ht
    first | subst vt | obtain ⟨i,j,k,p,q,rfl,hn,hy,hz,hl,hr⟩ := ht
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    simp only [body,lookup_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [balanced_map.lookup]
    first
    | apply Eval_Con _ _ _ [] (TypeStamp (mlit "None") 2 0)
      refine ⟨h5,trivial,?_⟩
      intro vs g; cases vs <;> simp [LIST_REL,O,OPTION_TYPE] at g ⊢
    | apply Aux.M5PartA.matEval (P := TERNARYCOMPARISONS_ORDERING_TYPE (cmp x y))
      · apply Eval_Arrow c
        apply Eval_Arrow b
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      intro w hw st
      cases he : cmp x y
      all_goals
        rw [he,TERNARYCOMPARISONS_ORDERING_TYPE] at hw
        subst w
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
      all_goals
        first
        | apply Eval_Arrow (ml_translator.Eq T l) _ (balanced_map.lookup cmp x)
          apply Eval_Arrow b _ (balanced_map.lookup cmp)
          apply Eval_Arrow C _ balanced_map.lookup
          · apply Eval_Var_Short _ _ (lift _ ihl); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        | apply Eval_Arrow (ml_translator.Eq T r) _ (balanced_map.lookup cmp x)
          apply Eval_Arrow b _ (balanced_map.lookup cmp)
          apply Eval_Arrow C _ balanced_map.lookup
          · apply Eval_Var_Short _ _ (lift _ ihr); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Eq; apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        | apply Eval_Con _ _ _ [(a z,_)] (TypeStamp (mlit "Some") 2 1)
          refine ⟨h6,⟨?_,trivial⟩,?_⟩
          · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          rintro (_|⟨w,_|ws⟩) g <;> simp [LIST_REL,O,OPTION_TYPE] at g ⊢ <;> exact g

/- HOL4: ((a ⟶ a ⟶ TERNARYCOMPARISONS_ORDERING_TYPE) ⟶ a ⟶ b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶
 BALANCED_MAP_BALANCED_MAP_TYPE a b) insert insert_v -/
end example_balanced_bst

namespace Aux.M7PartD
open example_balanced_bst
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open balanced_map (Bin Tip)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

theorem mapTip {a : α → v → Prop} {b : β → v → Prop} {e : sem_env v}
    (h : nsLookup e.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 3 0)) :
    Eval e (ast.Con (some (Short (mlit "Tip"))) []) (BALANCED_MAP_BALANCED_MAP_TYPE a b Tip) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Tip") 3 0)
  refine ⟨h,trivial,?_⟩
  intro vs g
  cases vs <;> simp [LIST_REL,BALANCED_MAP_BALANCED_MAP_TYPE] at g ⊢

theorem mapBin {a : α → v → Prop} {b : β → v → Prop} {e : sem_env v}
    {n : Nat} {x : α} {y : β} {l r : balanced_map.balanced_map α β} {i j k p q : ast.exp}
    (h : nsLookup e.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 3 1))
    (hn : Eval e i (NUM n)) (hx : Eval e j (a x)) (hy : Eval e k (b y))
    (hl : Eval e p (BALANCED_MAP_BALANCED_MAP_TYPE a b l))
    (hr : Eval e q (BALANCED_MAP_BALANCED_MAP_TYPE a b r)) :
    Eval e (ast.Con (some (Short (mlit "Bin"))) [i,j,k,p,q])
      (BALANCED_MAP_BALANCED_MAP_TYPE a b (Bin n x y l r)) := by
  apply Eval_Con _ _ _ [(NUM n,i),(a x,j),(b y,k),(BALANCED_MAP_BALANCED_MAP_TYPE a b l,p),
    (BALANCED_MAP_BALANCED_MAP_TYPE a b r,q)] (TypeStamp (mlit "Bin") 3 1)
  refine ⟨h,⟨hn,hx,hy,hl,hr,trivial⟩,?_⟩
  rintro (_|⟨u,_|⟨w,_|⟨z,_|⟨s,_|⟨t,_|vs⟩⟩⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨u,w,z,s,t,rfl,g⟩

theorem mapBalanceL (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b) (BALANCED_MAP_BALANCED_MAP_TYPE a b))))
      balanced_map.balanceL balancel_v := by
  set_option maxHeartbeats 32000000 in
  let T := BALANCED_MAP_BALANCED_MAP_TYPE a b
  let base := merge_env example_balanced_bst_env_6 init_env
  have h0 : nsLookup base.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 3 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 3 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [base,mlit] at h0 h1
  have deltaEval : NUM balanced_map.delta delta_v := by rfl
  unfold balancel_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vy y hy
  apply Eval_Fun
  intro vl l hl
  apply Eval_Fun
  intro vr r hr
  apply Aux.M5PartA.matEval (P := fun w => w = vl)
  · apply Eval_Var_Short (fun w => w = vl) vl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl stl
  cases l
  all_goals
    have hol := hl
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hl
    first | subst vl | obtain ⟨vln,vlx,vly,vll,vlr,rfl,hln,hlx,hly,hll,hlr⟩ := hl
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
  · apply Aux.M5PartA.matEval (P := fun w => w = vr)
    · apply Eval_Var_Short (fun w => w = vr) vr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl str
    cases r
    all_goals
      have hor := hr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hr
      first | subst vr | obtain ⟨vrn,vrx,vry,vrl,vrr,rfl,hrn,hrx,hry,hrl,hrr⟩ := hr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact mapTip h0
      · exact mapTip h0
    rename_i rn rx ry rl rr
    simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · exact mapTip h0
    · apply mapBin
      · exact h1
      · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rename_i ln lx ly ll lr
  apply Aux.M5PartA.matEval (P := fun w => w = vr)
  · apply Eval_Var_Short (fun w => w = vr) vr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl str
  cases r
  all_goals
    have hor := hr
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hr
    first | subst vr | obtain ⟨vrn,vrx,vry,vrl,vrr,rfl,hrn,hrx,hry,hrl,hrr⟩ := hr
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
  · apply Aux.M5PartA.matEval (P := fun w => w = vll)
    · apply Eval_Var_Short (fun w => w = vll) vll rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl stll
    cases ll
    all_goals
      have holl := hll
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hll
      first | subst vll | obtain ⟨vlln,vllx,vlly,vlll,vllr,rfl,hlln,hllx,hlly,hlll,hllr⟩ := hll
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · apply Aux.M5PartA.matEval (P := fun w => w = vlr)
      · apply Eval_Var_Short (fun w => w = vlr) vlr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl stlr
      cases lr
      all_goals
        have holr := hlr
        rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hlr
        first | subst vlr | obtain ⟨vlrn,vlrx,vlry,vlrl,vlrr,rfl,hlrn,hlrx,hlry,hlrl,hlrr⟩ := hlr
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
      · simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size]
        apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 2
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · exact mapTip h0
          · exact mapTip h0
        · exact mapTip h0
      rename_i lrn lrx lry lrl lrr
      simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 3
      · apply Eval_Var_Short _ _ hlrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
    rename_i lln llx lly lll llr
    apply Aux.M5PartA.matEval (P := fun w => w = vlr)
    · apply Eval_Var_Short (fun w => w = vlr) vlr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl stlr
    cases lr
    all_goals
      have holr := hlr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hlr
      first | subst vlr | obtain ⟨vlrn,vlrx,vlry,vlrl,vlrr,rfl,hlrn,hlrx,hlry,hlrl,hlrr⟩ := hlr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 3
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
    rename_i lrn lrx lry lrl lrr
    apply Aux.M5PartA.ifBool (p := lrn < balanced_map.ratio * lln)
    · apply Eval_NUM_LESS
      · apply Eval_Var_Short _ _ hlrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_NUM_MULT
      · apply Eval_Var_Short _ _ ratio_v_thm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro smaller
      simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,smaller]
      apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hlrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hlrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
    intro smaller
    simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,smaller]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hllr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact mapTip h0
  rename_i rn rx ry rl rr
  apply Aux.M5PartA.ifBool (p := ln > balanced_map.delta * rn)
  · apply Eval_NUM_GREATER
    · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_NUM_MULT
    · apply Eval_Var_Short _ _ deltaEval; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · intro bigger
    apply Aux.M5PartA.matEval (P := fun w => w = vll)
    · apply Eval_Var_Short (fun w => w = vll) vll rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl stll
    cases ll
    all_goals
      have holl := hll
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hll
      first | subst vll | obtain ⟨vlln,vllx,vlly,vlll,vllr,rfl,hlln,hllx,hlly,hlll,hllr⟩ := hll
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · cases lr <;> simp [balanced_map.balanceL,balanced_map.size,bigger] <;> exact mapTip h0
    rename_i lln llx lly lll llr
    apply Aux.M5PartA.matEval (P := fun w => w = vlr)
    · apply Eval_Var_Short (fun w => w = vlr) vlr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl stlr
    cases lr
    all_goals
      have holr := hlr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hlr
      first | subst vlr | obtain ⟨vlrn,vlrx,vlry,vlrl,vlrr,rfl,hlrn,hlrx,hlry,hlrl,hlrr⟩ := hlr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger]
      exact mapTip h0
    rename_i lrn lrx lry lrl lrr
    apply Aux.M5PartA.ifBool (p := lrn < balanced_map.ratio * lln)
    · apply Eval_NUM_LESS
      · apply Eval_Var_Short _ _ hlrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_NUM_MULT
      · apply Eval_Var_Short _ _ ratio_v_thm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro smaller
      simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger,smaller]
      rw [Nat.add_right_comm 1 lrn rn]
      apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ holl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_NUM_ADD
          · apply Eval_NUM_ADD
            · exact Eval_Val_NUM _ 1
            · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ holr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro smaller
    simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger,smaller]
    have reorder := Nat.add_right_comm 1 (balanced_map.size lrr) rn
    unfold balanced_map.size at reorder
    rw [reorder]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hlln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ holl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  intro bigger
  simp [balanced_map.balanceL,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger]
  apply mapBin
  · exact h1
  · apply Eval_NUM_ADD
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply mapBin
    · exact h1
    · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply mapBin
    · exact h1
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

theorem mapBalanceR (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b) (BALANCED_MAP_BALANCED_MAP_TYPE a b))))
      balanced_map.balanceR balancer_v := by
  set_option maxHeartbeats 32000000 in
  let T := BALANCED_MAP_BALANCED_MAP_TYPE a b
  let base := merge_env example_balanced_bst_env_7 init_env
  have h0 : nsLookup base.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 3 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 3 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [base,mlit] at h0 h1
  have deltaEval : NUM balanced_map.delta delta_v := by rfl
  unfold balancer_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vy y hy
  apply Eval_Fun
  intro vl l hl
  apply Eval_Fun
  intro vr r hr
  apply Aux.M5PartA.matEval (P := fun w => w = vl)
  · apply Eval_Var_Short (fun w => w = vl) vl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl stl
  cases l
  all_goals
    have hol := hl
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hl
    first | subst vl | obtain ⟨vln,vlx,vly,vll,vlr,rfl,hln,hlx,hly,hll,hlr⟩ := hl
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
  · apply Aux.M5PartA.matEval (P := fun w => w = vr)
    · apply Eval_Var_Short (fun w => w = vr) vr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl str
    cases r
    all_goals
      have hor := hr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hr
      first | subst vr | obtain ⟨vrn,vrx,vry,vrl,vrr,rfl,hrn,hrx,hry,hrl,hrr⟩ := hr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact mapTip h0
      · exact mapTip h0
    rename_i rn rx ry rl rr
    apply Aux.M5PartA.matEval (P := fun w => w = vrl)
    · apply Eval_Var_Short (fun w => w = vrl) vrl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl strl
    cases rl
    all_goals
      have horl := hrl
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hrl
      first | subst vrl | obtain ⟨vrln,vrlx,vrly,vrll,vrlr,rfl,hrln,hrlx,hrly,hrll,hrlr⟩ := hrl
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · apply Aux.M5PartA.matEval (P := fun w => w = vrr)
      · apply Eval_Var_Short (fun w => w = vrr) vrr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl strr
      cases rr
      all_goals
        have horr := hrr
        rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hrr
        first | subst vrr | obtain ⟨vrrn,vrrx,vrry,vrrl,vrrr,rfl,hrrn,hrrx,hrry,hrrl,hrrr⟩ := hrr
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
      · simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size]
        apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 2
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · exact mapTip h0
          · exact mapTip h0
      rename_i rrn rrx rry rrl rrr
      simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 3
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i rln rlx rly rll rlr
    apply Aux.M5PartA.matEval (P := fun w => w = vrr)
    · apply Eval_Var_Short (fun w => w = vrr) vrr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl strr
    cases rr
    all_goals
      have horr := hrr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hrr
      first | subst vrr | obtain ⟨vrrn,vrrx,vrry,vrrl,vrrr,rfl,hrrn,hrrx,hrry,hrrl,hrrr⟩ := hrr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size]
      apply mapBin
      · exact h1
      · exact Eval_Val_NUM _ 3
      · apply Eval_Var_Short _ _ hrlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
      · apply mapBin
        · exact h1
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · exact mapTip h0
    rename_i rrn rrx rry rrl rrr
    apply Aux.M5PartA.ifBool (p := rln < balanced_map.ratio * rrn)
    · apply Eval_NUM_LESS
      · apply Eval_Var_Short _ _ hrln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_NUM_MULT
      · apply Eval_Var_Short _ _ ratio_v_thm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro smaller
      simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,smaller]
      apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hrln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact mapTip h0
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hrln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro smaller
    simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,smaller]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact mapTip h0
      · apply Eval_Var_Short _ _ hrll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rename_i ln lx ly ll lr
  apply Aux.M5PartA.matEval (P := fun w => w = vr)
  · apply Eval_Var_Short (fun w => w = vr) vr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl str
  cases r
  all_goals
    have hor := hr
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hr
    first | subst vr | obtain ⟨vrn,vrx,vry,vrl,vrr,rfl,hrn,hrx,hry,hrl,hrr⟩ := hr
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
  · simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · exact mapTip h0
  rename_i rn rx ry rl rr
  apply Aux.M5PartA.ifBool (p := rn > balanced_map.delta * ln)
  · apply Eval_NUM_GREATER
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_NUM_MULT
    · apply Eval_Var_Short _ _ deltaEval; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · intro bigger
    apply Aux.M5PartA.matEval (P := fun w => w = vrl)
    · apply Eval_Var_Short (fun w => w = vrl) vrl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl strl
    cases rl
    all_goals
      have horl := hrl
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hrl
      first | subst vrl | obtain ⟨vrln,vrlx,vrly,vrll,vrlr,rfl,hrln,hrlx,hrly,hrll,hrlr⟩ := hrl
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · cases rr <;> simp [balanced_map.balanceR,balanced_map.size,bigger] <;> exact mapTip h0
    rename_i rln rlx rly rll rlr
    apply Aux.M5PartA.matEval (P := fun w => w = vrr)
    · apply Eval_Var_Short (fun w => w = vrr) vrr rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl strr
    cases rr
    all_goals
      have horr := hrr
      rw [BALANCED_MAP_BALANCED_MAP_TYPE] at hrr
      first | subst vrr | obtain ⟨vrrn,vrrx,vrry,vrrl,vrrr,rfl,hrrn,hrrx,hrry,hrrl,hrrr⟩ := hrr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger]
      exact mapTip h0
    rename_i rrn rrx rry rrl rrr
    apply Aux.M5PartA.ifBool (p := rln < balanced_map.ratio * rrn)
    · apply Eval_NUM_LESS
      · apply Eval_Var_Short _ _ hrln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_NUM_MULT
      · apply Eval_Var_Short _ _ ratio_v_thm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro smaller
      simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger,smaller]
      rw [Nat.add_right_comm 1 rln ln, Nat.add_right_comm 1 rn ln]
      apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_NUM_ADD
          · apply Eval_NUM_ADD
            · exact Eval_Val_NUM _ 1
            · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ horl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ horr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro smaller
    simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger,smaller]
    have reorder := Nat.add_right_comm 1 (balanced_map.size rll) ln
    unfold balanced_map.size at reorder
    rw [reorder, Nat.add_right_comm 1 rn ln]
    apply mapBin
    · exact h1
    · apply Eval_NUM_ADD
      · apply Eval_NUM_ADD
        · exact Eval_Val_NUM _ 1
        · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply mapBin
        · exact h1
        · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply mapBin
      · exact h1
      · apply Eval_NUM_ADD
        · apply Eval_NUM_ADD
          · exact Eval_Val_NUM _ 1
          · apply Eval_Var_Short _ _ hrrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow T _ balanced_map.size
          · apply Eval_Var_Short _ _ (size_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hrlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hrlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ horr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  intro bigger
  simp [balanced_map.balanceR,balanced_map.bin,balanced_map.singleton,balanced_map.size,bigger]
  apply mapBin
  · exact h1
  · apply Eval_NUM_ADD
    · apply Eval_NUM_ADD
      · exact Eval_Val_NUM _ 1
      · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply mapBin
    · exact h1
    · apply Eval_Var_Short _ _ hln; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hly; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hll; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hlr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply mapBin
    · exact h1
    · apply Eval_Var_Short _ _ hrn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hry; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hrr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

end Aux.M7PartD

namespace example_balanced_bst
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open balanced_map (Bin Tip)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

open Aux.M7PartD

theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a TERNARYCOMPARISONS_ORDERING_TYPE))
      (Arrow a (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b)
        (BALANCED_MAP_BALANCED_MAP_TYPE a b))))
      balanced_map.insert insert_v := by
  let T := BALANCED_MAP_BALANCED_MAP_TYPE a b
  let C := Arrow a (Arrow a TERNARYCOMPARISONS_ORDERING_TYPE)
  let O := T
  let E := merge_env example_balanced_bst_env_8 init_env
  let base := write (mlit "insert") insert_v E
  let body := match insert_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "insert"))
  let run := fun (t : balanced_map.balanced_map α β) =>
    ∀ cmp x val vc vx vv vt, C cmp vc → a x vx → b val vv → T t vt →
      ml_translator.Eval (write (mlit "v8") vt (write (mlit "v9") vv (write (mlit "v7") vx (write (mlit "v6") vc base))))
        body (O (balanced_map.insert cmp x val t))
  have curry : ∀ R : balanced_map.balanced_map α β → v → Prop,
      (∀ t cmp x val vc vx vv vt, C cmp vc → a x vx → b val vv → R t vt →
       ml_translator.Eval (write (mlit "v8") vt (write (mlit "v9") vv (write (mlit "v7") vx (write (mlit "v6") vc base))))
        body (O (balanced_map.insert cmp x val t))) →
      Arrow C (Arrow a (Arrow b (Arrow R O))) balanced_map.insert insert_v := by
    intro R f cmp vc hc rs po
    have ev : ml_translator.Eval (write (mlit "v6") vc base)
        (ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") body)))
        (Arrow a (Arrow b (Arrow R O)) (balanced_map.insert cmp)) := by
      apply Eval_Fun
      intro vx x hx
      apply Eval_Fun
      intro vv val hv
      apply Eval_Fun
      intro vt t ht
      exact f t cmp x val vc vx vv vt hc hx hv ht
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,insert_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ t, run t →
      Arrow C (Arrow a (Arrow b (Arrow (ml_translator.Eq T t) O))) balanced_map.insert insert_v := by
    intro t h
    apply curry
    rintro _ cmp x val vc vx vv vt hc hx hv ⟨rfl,ht⟩
    exact h cmp x val vc vx vv vt hc hx hv ht
  have h0 : nsLookup base.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 3 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 3 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup base.c (Short (mlit "Less")) = some (0,TypeStamp (mlit "Less") 4 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup base.c (Short (mlit "Equal")) = some (0,TypeStamp (mlit "Equal") 4 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup base.c (Short (mlit "Greater")) = some (0,TypeStamp (mlit "Greater") 4 2) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h5 : nsLookup base.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h6 : nsLookup base.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4
  suffices all : ∀ t, run t from curry T all
  intro t
  induction t with
  | Tip | Bin n y z l r ihl ihr =>
    intro cmp x val vc vx vv vt hc hx hv ht
    unfold T at ht
    rw [BALANCED_MAP_BALANCED_MAP_TYPE] at ht
    first | subst vt | obtain ⟨i,j,k,p,q,rfl,hn,hy,hz,hl,hr⟩ := ht
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    simp only [body,insert_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [balanced_map.insert]
    first
    | apply Eval_Arrow b
      apply Eval_Arrow a
      · apply Eval_Var_Short _ _ (singleton_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    | apply Aux.M5PartA.matEval (P := TERNARYCOMPARISONS_ORDERING_TYPE (cmp x y))
      · apply Eval_Arrow a
        apply Eval_Arrow a
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      intro w hw st
      cases he : cmp x y
      all_goals
        rw [he,TERNARYCOMPARISONS_ORDERING_TYPE] at hw
        subst w
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
      all_goals
        first
        | apply Eval_Arrow T _ (balanced_map.balanceL y z _)
          apply Eval_Arrow T
          apply Eval_Arrow b
          apply Eval_Arrow a
          · apply Eval_Var_Short _ _ (mapBalanceL a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Arrow (ml_translator.Eq T l) _ (balanced_map.insert cmp x val)
            apply Eval_Arrow b _ (balanced_map.insert cmp x)
            apply Eval_Arrow a _ (balanced_map.insert cmp)
            apply Eval_Arrow C _ balanced_map.insert
            · apply Eval_Var_Short _ _ (lift _ ihl); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        | apply Eval_Arrow T _ (balanced_map.balanceR y z _)
          apply Eval_Arrow T
          apply Eval_Arrow b
          apply Eval_Arrow a
          · apply Eval_Var_Short _ _ (mapBalanceR a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Arrow (ml_translator.Eq T r) _ (balanced_map.insert cmp x val)
            apply Eval_Arrow b _ (balanced_map.insert cmp x)
            apply Eval_Arrow a _ (balanced_map.insert cmp)
            apply Eval_Arrow C _ balanced_map.insert
            · apply Eval_Var_Short _ _ (lift _ ihr); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            apply Eval_Eq; apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        | apply mapBin
          · exact h1
          · apply Eval_Var_Short _ _ hn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: NUM delta delta_v -/
theorem delta_v_thm : NUM balanced_map.delta delta_v := by
  rfl

/- HOL4: (a ⟶ b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b)
  balanceR balancer_v -/
theorem balancer_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b) (BALANCED_MAP_BALANCED_MAP_TYPE a b))))
      balanced_map.balanceR balancer_v := by
  exact mapBalanceR a b

/- HOL4: (a ⟶ b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b ⟶ BALANCED_MAP_BALANCED_MAP_TYPE a b)
  balanceL balancel_v -/
theorem balancel_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b)
      (Arrow (BALANCED_MAP_BALANCED_MAP_TYPE a b) (BALANCED_MAP_BALANCED_MAP_TYPE a b))))
      balanced_map.balanceL balancel_v := by
  exact mapBalanceL a b

end example_balanced_bst

