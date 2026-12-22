import CakeML.Translator.MlTranslator
import CakeML.Basis.MapProg
import CakeML.Basis.Pure.Mlset

noncomputable section
open Classical
namespace SetProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open MapProg balanced_map std_prelude CharProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀a0.
    deletefindmin_side a0 ⇔
    ∀x10_v13_ x9_v12_ x8_v11_ x7_v10_ x6_v9_.
      (a0 = Tip ⇒ F) ∧
      (a0 = Bin x10_v13_ x9_v12_ x8_v11_ x7_v10_ x6_v9_ ⇒
       ∀x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_.
         x7_v10_ = Bin x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ⇒
         T ∧ deletefindmin_side (Bin x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_)) -/
def deletefindmin_side (t : Tree α β) := t ≠ Tip
/- HOL4: ∀a0.
    deletefindmax_side a0 ⇔
    ∀x10_v13_ x9_v12_ x8_v11_ x7_v10_ x6_v9_.
      (a0 = Tip ⇒ F) ∧
      (a0 = Bin x10_v13_ x9_v12_ x8_v11_ x7_v10_ x6_v9_ ⇒
       ∀x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_.
         x6_v9_ = Bin x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ⇒
         T ∧ deletefindmax_side (Bin x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_)) -/
def deletefindmax_side (t : Tree α β) := t ≠ Tip
/- HOL4: ∀v23 v24.
    glue_side v23 v24 ⇔
    ∀v22 v21 v20 v19 v18.
      v23 = Bin v22 v21 v20 v19 v18 ⇒
      ∀v17 v16 v15 v14 v13.
        v24 = Bin v17 v16 v15 v14 v13 ⇒
        (size (Bin v22 v21 v20 v19 v18) > size (Bin v17 v16 v15 v14 v13) ⇒ deletefindmax_side (Bin v22 v21 v20 v19 v18)) ∧
        (¬(size (Bin v22 v21 v20 v19 v18) > size (Bin v17 v16 v15 v14 v13)) ⇒
         deletefindmin_side (Bin v17 v16 v15 v14 v13)) -/
def glue_side (l r : Tree α β) :=
  l ≠ Tip → r ≠ Tip →
    if balanced_map.size l > balanced_map.size r then deletefindmax_side l else deletefindmin_side r
/- HOL4: NUM delta delta_v -/
def delta_v := NUM_v balanced_map.delta
/- HOL4: ∀po. delta_refs po = [] -/
def delta_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure deltaOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: delta_po -/
def delta_po := (Classical.choice (inferInstance : Nonempty deltaOracle)).fn
/- HOL4: NUM ratio ratio_v -/
def ratio_v := NUM_v balanced_map.ratio
/- HOL4: ∀po. ratio_refs po = [] -/
def ratio_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ratioOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ratio_po -/
def ratio_po := (Classical.choice (inferInstance : Nonempty ratioOracle)).fn
/- HOL4: ((a --> a --> ORDERING_TYPE) --> MLSET_TYPE a) mlset$empty empty_1_v_0 -/
def empty_1_v := Conv (some (TypeStamp (mlit "Tip") 9 0)) []
/- HOL4: ∀po. empty_1_refs po = [] -/
def empty_1_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure empty_1Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_1_po -/
def empty_1_po := (Classical.choice (inferInstance : Nonempty empty_1Oracle)).fn
/- HOL4: ∀a x_2_x1_1_ x_1_x1_2_ v.
    MLSET_TYPE a (mlset$Set x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Set» 11 0)) [v1_1; v1_2] ∧ (a --> a --> ORDERING_TYPE) x_2_x1_1_ v1_1 ∧
      BALANCED_MAP_TYPE a UNIT_TYPE x_1_x1_2_ v1_2 -/
def MLSET_TYPE (a : α → v → Prop) (s : mlset.mlset α) (w : v) :=
  ∃ x y, w = Conv (some (TypeStamp (mlit "Set") 11 0)) [x,y] ∧ Arrow a (Arrow a ORDERING_TYPE) s.cmp x ∧ BALANCED_MAP_TYPE a UNIT_TYPE s.tree y
/- HOL4: ∀t_'a_v f b.
    MLSET_v t_'a_v (mlset$Set f b) =
    Conv (SOME (TypeStamp «Set» 11 0)) [DUMMY_TYPE_REP_v f; BALANCED_MAP_v t_'a_v UNIT_v b] -/
def MLSET_v (a : α → v) (s : mlset.mlset α) :=
  Conv (some (TypeStamp (mlit "Set") 11 0)) [DUMMY_TYPE_REP_v s.cmp,BALANCED_MAP_v a UNIT_v s.tree]
/- HOL4: SetProg_env = write_cons «Set» (2,TypeStamp «Set» 11 0) empty_env -/
def SetProg_env : sem_env v :=
  write_cons (mlit "Set") (2,TypeStamp (mlit "Set") 11 0) empty_env
/- HOL4: size_1_v =
  Closure (merge_env SetProg_env (merge_env MapProg_env_74 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def size_1_v : v :=
  Closure (merge_env SetProg_env (merge_env MapProg_env_74 init_env)) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v5")))])
/- HOL4: SetProg_env_0 = write «size» size_1_v SetProg_env -/
def SetProg_env_0 : sem_env v :=
  write (mlit "size") size_1_v SetProg_env
/- HOL4: singleton_1_v =
  Closure (merge_env SetProg_env_0 (merge_env MapProg_env_74 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Bin»))
          [Lit (IntLit 1); Var (Short «v1»); Var (Short «v2»); Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []])) -/
def singleton_1_v : v :=
  Closure (merge_env SetProg_env_0 (merge_env MapProg_env_74 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]))
/- HOL4: SetProg_env_1 = write «singleton» singleton_1_v SetProg_env_0 -/
def SetProg_env_1 : sem_env v :=
  write (mlit "singleton") singleton_1_v SetProg_env_0
/- HOL4: foldl_1_v =
  Recclosure (merge_env SetProg_env_1 (merge_env MapProg_env_74 init_env))
    [(«foldl_1»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «foldl_1»); Var (Short «v4»)];
                      App Opapp [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»)]]; Var (Short «v1»)])])))]
    «foldl_1» -/
def foldl_1_v : v :=
  Recclosure (merge_env SetProg_env_1 (merge_env MapProg_env_74 init_env)) [((mlit "foldl_1"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_1")), ast.Var (Short (mlit "v4"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])])))] (mlit "foldl_1")
/- HOL4: SetProg_env_2 = write «foldl_1» foldl_1_v SetProg_env_1 -/
def SetProg_env_2 : sem_env v :=
  write (mlit "foldl_1") foldl_1_v SetProg_env_1
/- HOL4: SetProg_env_3 = write «ratio» ratio_v SetProg_env_2 -/
def SetProg_env_3 : sem_env v :=
  write (mlit "ratio") ratio_v SetProg_env_2
/- HOL4: SetProg_env_4 = write «delta» delta_v SetProg_env_3 -/
def SetProg_env_4 : sem_env v :=
  write (mlit "delta") delta_v SetProg_env_3
/- HOL4: balancel_v =
  Closure (merge_env SetProg_env_4 (merge_env MapProg_env_74 init_env)) «v41»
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
  Closure (merge_env SetProg_env_4 (merge_env MapProg_env_74 init_env)) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v20"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Tip"))) []]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Tip"))) []]]))])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v40")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v35"))]]) (ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v25")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v30"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v36")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v23")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v30"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v22"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v21"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v21")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: SetProg_env_5 = write «balancel» balancel_v SetProg_env_4 -/
def SetProg_env_5 : sem_env v :=
  write (mlit "balancel") balancel_v SetProg_env_4
/- HOL4: balancer_v =
  Closure (merge_env SetProg_env_5 (merge_env MapProg_env_74 init_env)) «v41»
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
  Closure (merge_env SetProg_env_5 (merge_env MapProg_env_74 init_env)) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v10"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v10"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]]))])])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v35")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v40"))]]) (ast.Mat (ast.Var (Short (mlit "v32"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v31"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v30")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v25"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v30"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v32"))], ast.Var (Short (mlit "v31"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v29")), ast.Var (Short (mlit "v28")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v27"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v27"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v25"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v26"))]], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v26")), ast.Var (Short (mlit "v31"))]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: SetProg_env_6 = write «balancer» balancer_v SetProg_env_5 -/
def SetProg_env_6 : sem_env v :=
  write (mlit "balancer") balancer_v SetProg_env_5
/- HOL4: deletefindmax_v =
  Recclosure (merge_env SetProg_env_6 (merge_env MapProg_env_74 init_env))
    [(«deletefindmax»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «Tip»)) [],Con NONE [Raise (Con (SOME (Short «Bind»)) []); Con (SOME (Short «Tip»)) []]);
         (Pcon (SOME (Short «Bin»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
          Mat (Var (Short «v9»))
            [(Pcon (SOME (Short «Tip»)) [],Con NONE [Con NONE [Var (Short «v12»); Var (Short «v11»)]; Var (Short «v10»)]);
             (Pcon (SOME (Short «Bin»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»],
              Let (SOME «v3»)
                (App Opapp
                   [Var (Short «deletefindmax»);
                    Con (SOME (Short «Bin»))
                      [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»)]])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [Var (Short «v2»);
                        App Opapp
                          [App Opapp
                             [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v12»)]; Var (Short «v11»)];
                              Var (Short «v10»)]; Var (Short «v1»)]])]))])])] «deletefindmax» -/
def deletefindmax_v : v :=
  Recclosure (merge_env SetProg_env_6 (merge_env MapProg_env_74 init_env)) [((mlit "deletefindmax"),(mlit "v14"), ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Raise (ast.Con (some (Short (mlit "Bind"))) []), ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Con none [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmax")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v1"))]])]))])])] (mlit "deletefindmax")
/- HOL4: SetProg_env_7 = write «deletefindmax» deletefindmax_v SetProg_env_6 -/
def SetProg_env_7 : sem_env v :=
  write (mlit "deletefindmax") deletefindmax_v SetProg_env_6
/- HOL4: deletefindmin_v =
  Recclosure (merge_env SetProg_env_7 (merge_env MapProg_env_74 init_env))
    [(«deletefindmin»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «Tip»)) [],Con NONE [Raise (Con (SOME (Short «Bind»)) []); Con (SOME (Short «Tip»)) []]);
         (Pcon (SOME (Short «Bin»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
          Mat (Var (Short «v10»))
            [(Pcon (SOME (Short «Tip»)) [],Con NONE [Con NONE [Var (Short «v12»); Var (Short «v11»)]; Var (Short «v9»)]);
             (Pcon (SOME (Short «Bin»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»],
              Let (SOME «v3»)
                (App Opapp
                   [Var (Short «deletefindmin»);
                    Con (SOME (Short «Bin»))
                      [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»)]])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [Var (Short «v2»);
                        App Opapp
                          [App Opapp
                             [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v12»)]; Var (Short «v11»)];
                              Var (Short «v1»)]; Var (Short «v9»)]])]))])])] «deletefindmin» -/
def deletefindmin_v : v :=
  Recclosure (merge_env SetProg_env_7 (merge_env MapProg_env_74 init_env)) [((mlit "deletefindmin"),(mlit "v14"), ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Raise (ast.Con (some (Short (mlit "Bind"))) []), ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Con none [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmin")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v9"))]])]))])])] (mlit "deletefindmin")
/- HOL4: SetProg_env_8 = write «deletefindmin» deletefindmin_v SetProg_env_7 -/
def SetProg_env_8 : sem_env v :=
  write (mlit "deletefindmin") deletefindmin_v SetProg_env_7
/- HOL4: glue_v =
  Closure (merge_env SetProg_env_8 (merge_env MapProg_env_74 init_env)) «v23»
    (Fun «v24»
       (Mat (Var (Short «v23»))
          [(Pcon (SOME (Short «Tip»)) [],Var (Short «v24»));
           (Pcon (SOME (Short «Bin»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
            Mat (Var (Short «v24»))
              [(Pcon (SOME (Short «Tip»)) [],
                Con (SOME (Short «Bin»))
                  [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»); Var (Short «v19»); Var (Short «v18»)]);
               (Pcon (SOME (Short «Bin»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                If
                  (App (Test (Compare Gt) IntT)
                     [App Opapp
                        [Var (Short «size»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»); Var (Short «v19»);
                            Var (Short «v18»)]];
                      App Opapp
                        [Var (Short «size»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»); Var (Short «v14»);
                            Var (Short «v13»)]]])
                  (Let (SOME «v6»)
                     (App Opapp
                        [Var (Short «deletefindmax»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»); Var (Short «v19»);
                            Var (Short «v18»)]])
                     (Mat (Var (Short «v6»))
                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                          App Opapp
                            [Mat (Var (Short «v5»))
                               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                 Fun «v1»
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «balancer»); Var (Short «v3»)]; Var (Short «v2»)];
                                          Var (Short «v1»)];
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»); Var (Short «v14»);
                                          Var (Short «v13»)]]))]; Var (Short «v4»)])]))
                  (Let (SOME «v12»)
                     (App Opapp
                        [Var (Short «deletefindmin»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»); Var (Short «v14»);
                            Var (Short «v13»)]])
                     (Mat (Var (Short «v12»))
                        [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                          App Opapp
                            [Mat (Var (Short «v11»))
                               [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                 Fun «v7»
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «balancel»); Var (Short «v9»)]; Var (Short «v8»)];
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»); Var (Short «v19»);
                                             Var (Short «v18»)]]; Var (Short «v7»)]))]; Var (Short «v10»)])])))])])) -/
def glue_v : v :=
  Closure (merge_env SetProg_env_8 (merge_env MapProg_env_74 init_env)) (mlit "v23") (ast.Fun (mlit "v24") (ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v24"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21"), ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")], ast.Mat (ast.Var (Short (mlit "v24"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]]) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmax")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.App Opapp [ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]))], ast.Var (Short (mlit "v4"))])])) (ast.Let (some (mlit "v12")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmin")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.App Opapp [ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Fun (mlit "v7") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]], ast.Var (Short (mlit "v7"))]))], ast.Var (Short (mlit "v10"))])])))])]))
/- HOL4: SetProg_env_9 = write «glue» glue_v SetProg_env_8 -/
def SetProg_env_9 : sem_env v :=
  write (mlit "glue") glue_v SetProg_env_8
/- HOL4: trim_help_greater_v =
  Recclosure (merge_env SetProg_env_9 (merge_env MapProg_env_74 init_env))
    [(«trim_help_greater»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If
                  (Log Orelse
                     (App Equality
                        [App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v7»)];
                         Con (SOME (Short «Less»)) []])
                     (App Equality
                        [App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v7»)];
                         Con (SOME (Short «Equal»)) []]))
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «trim_help_greater»); Var (Short «v6»)]; Var (Short «v7»)];
                      Var (Short «v1»)])
                  (Con (SOME (Short «Bin»))
                     [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]))])))]
    «trim_help_greater» -/
def trim_help_greater_v : v :=
  Recclosure (merge_env SetProg_env_9 (merge_env MapProg_env_74 init_env)) [((mlit "trim_help_greater"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Less"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_greater")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))])))] (mlit "trim_help_greater")
/- HOL4: SetProg_env_10 = write «trim_help_greater» trim_help_greater_v SetProg_env_9 -/
def SetProg_env_10 : sem_env v :=
  write (mlit "trim_help_greater") trim_help_greater_v SetProg_env_9
/- HOL4: trim_help_lesser_v =
  Recclosure (merge_env SetProg_env_10 (merge_env MapProg_env_74 init_env))
    [(«trim_help_lesser»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If
                  (Log Orelse
                     (App Equality
                        [App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v7»)];
                         Con (SOME (Short «Greater»)) []])
                     (App Equality
                        [App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v7»)];
                         Con (SOME (Short «Equal»)) []]))
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «trim_help_lesser»); Var (Short «v6»)]; Var (Short «v7»)];
                      Var (Short «v2»)])
                  (Con (SOME (Short «Bin»))
                     [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]))])))]
    «trim_help_lesser» -/
def trim_help_lesser_v : v :=
  Recclosure (merge_env SetProg_env_10 (merge_env MapProg_env_74 init_env)) [((mlit "trim_help_lesser"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Greater"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_lesser")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))])))] (mlit "trim_help_lesser")
/- HOL4: SetProg_env_11 = write «trim_help_lesser» trim_help_lesser_v SetProg_env_10 -/
def SetProg_env_11 : sem_env v :=
  write (mlit "trim_help_lesser") trim_help_lesser_v SetProg_env_10
/- HOL4: trim_help_middle_v =
  Recclosure (merge_env SetProg_env_11 (merge_env MapProg_env_74 init_env))
    [(«trim_help_middle»,«v10»,
      Fun «v8»
        (Fun «v11»
           (Fun «v9»
              (Mat (Con NONE [Var (Short «v8»); Var (Short «v9»)])
                 [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                   Mat (Var (Short «v6»))
                     [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                      (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                       If
                         (Log Orelse
                            (App Equality
                               [App Opapp [App Opapp [Var (Short «v10»); Var (Short «v4»)]; Var (Short «v7»)];
                                Con (SOME (Short «Less»)) []])
                            (App Equality
                               [App Opapp [App Opapp [Var (Short «v10»); Var (Short «v4»)]; Var (Short «v7»)];
                                Con (SOME (Short «Equal»)) []]))
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «trim_help_middle»); Var (Short «v10»)]; Var (Short «v7»)];
                                Var (Short «v11»)]; Var (Short «v1»)])
                         (If
                            (Log Orelse
                               (App Equality
                                  [App Opapp [App Opapp [Var (Short «v10»); Var (Short «v4»)]; Var (Short «v11»)];
                                   Con (SOME (Short «Greater»)) []])
                               (App Equality
                                  [App Opapp [App Opapp [Var (Short «v10»); Var (Short «v4»)]; Var (Short «v11»)];
                                   Con (SOME (Short «Equal»)) []]))
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «trim_help_middle»); Var (Short «v10»)]; Var (Short «v7»)];
                                   Var (Short «v11»)]; Var (Short «v2»)])
                            (Con (SOME (Short «Bin»))
                               [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                Var (Short «v1»)])))])]))))] «trim_help_middle» -/
def trim_help_middle_v : v :=
  Recclosure (merge_env SetProg_env_11 (merge_env MapProg_env_74 init_env)) [((mlit "trim_help_middle"),(mlit "v10"), ast.Fun (mlit "v8") (ast.Fun (mlit "v11") (ast.Fun (mlit "v9") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v9"))]) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Less"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v1"))]) (ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Greater"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])]))))] (mlit "trim_help_middle")
/- HOL4: SetProg_env_12 = write «trim_help_middle» trim_help_middle_v SetProg_env_11 -/
def SetProg_env_12 : sem_env v :=
  write (mlit "trim_help_middle") trim_help_middle_v SetProg_env_11
/- HOL4: trim_v =
  Closure (merge_env SetProg_env_12 (merge_env MapProg_env_74 init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Fun «v7»
             (Mat (Var (Short «v5»))
                [(Pcon (SOME (Short «None»)) [],
                  Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «None»)) [],Var (Short «v7»));
                     (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «trim_help_lesser»); Var (Short «v4»)]; Var (Short «v1»)];
                         Var (Short «v7»)])]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                  Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «None»)) [],
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «trim_help_greater»); Var (Short «v4»)]; Var (Short «v3»)];
                         Var (Short «v7»)]);
                     (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                      App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «trim_help_middle»); Var (Short «v4»)]; Var (Short «v3»)];
                            Var (Short «v2»)]; Var (Short «v7»)])])])))) -/
def trim_v : v :=
  Closure (merge_env SetProg_env_12 (merge_env MapProg_env_74 init_env)) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_lesser")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v7"))])]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_greater")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))])])]))))
/- HOL4: SetProg_env_13 = write «trim» trim_v SetProg_env_12 -/
def SetProg_env_13 : sem_env v :=
  write (mlit "trim") trim_v SetProg_env_12
/- HOL4: insertmin_v =
  Recclosure (merge_env SetProg_env_13 (merge_env MapProg_env_74 init_env))
    [(«insertmin»,«v6»,
      Fun «v8»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Tip»)) [],
                App Opapp [App Opapp [Var (Short «singleton»); Var (Short «v6»)]; Var (Short «v8»)]);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v4»)]; Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «insertmin»); Var (Short «v6»)]; Var (Short «v8»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])))] «insertmin» -/
def insertmin_v : v :=
  Recclosure (merge_env SetProg_env_13 (merge_env MapProg_env_74 init_env)) [((mlit "insertmin"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmin")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])])))] (mlit "insertmin")
/- HOL4: SetProg_env_14 = write «insertmin» insertmin_v SetProg_env_13 -/
def SetProg_env_14 : sem_env v :=
  write (mlit "insertmin") insertmin_v SetProg_env_13
/- HOL4: insertmax_v =
  Recclosure (merge_env SetProg_env_14 (merge_env MapProg_env_74 init_env))
    [(«insertmax»,«v6»,
      Fun «v8»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Tip»)) [],
                App Opapp [App Opapp [Var (Short «singleton»); Var (Short «v6»)]; Var (Short «v8»)]);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «insertmax»); Var (Short «v6»)]; Var (Short «v8»)];
                      Var (Short «v1»)]])])))] «insertmax» -/
def insertmax_v : v :=
  Recclosure (merge_env SetProg_env_14 (merge_env MapProg_env_74 init_env)) [((mlit "insertmax"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmax")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v1"))]])])))] (mlit "insertmax")
/- HOL4: SetProg_env_15 = write «insertmax» insertmax_v SetProg_env_14 -/
def SetProg_env_15 : sem_env v :=
  write (mlit "insertmax") insertmax_v SetProg_env_14
/- HOL4: bin_v =
  Closure (merge_env SetProg_env_15 (merge_env MapProg_env_74 init_env)) «v1»
    (Fun «v4»
       (Fun «v2»
          (Fun «v3»
             (Con (SOME (Short «Bin»))
                [App (Arith Add IntT)
                   [App (Arith Add IntT)
                      [App Opapp [Var (Short «size»); Var (Short «v2»)];
                       App Opapp [Var (Short «size»); Var (Short «v3»)]]; Lit (IntLit 1)]; Var (Short «v1»);
                 Var (Short «v4»); Var (Short «v2»); Var (Short «v3»)])))) -/
def bin_v : v :=
  Closure (merge_env SetProg_env_15 (merge_env MapProg_env_74 init_env)) (mlit "v1") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v3"))]], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]))))
/- HOL4: SetProg_env_16 = write «bin» bin_v SetProg_env_15 -/
def SetProg_env_16 : sem_env v :=
  write (mlit "bin") bin_v SetProg_env_15
/- HOL4: link_v =
  Recclosure (merge_env SetProg_env_16 (merge_env MapProg_env_74 init_env))
    [(«link»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «Tip»)) [],
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «insertmin»); Var (Short «v11»)]; Var (Short «v12»)];
                      Var (Short «v14»)]);
                  (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                   Mat (Var (Short «v14»))
                     [(Pcon (SOME (Short «Tip»)) [],
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «insertmax»); Var (Short «v11»)]; Var (Short «v12»)];
                          Con (SOME (Short «Bin»))
                            [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]]);
                      (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                       If
                         (App (Test (Compare Lt) IntT)
                            [App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v10»)]; Var (Short «v5»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v4»)]; Var (Short «v3»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [App Opapp [Var (Short «link»); Var (Short «v11»)]; Var (Short «v12»)];
                                      Con (SOME (Short «Bin»))
                                        [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                         Var (Short «v6»)]]; Var (Short «v2»)]]; Var (Short «v1»)])
                         (If
                            (App (Test (Compare Lt) IntT)
                               [App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v5»)]; Var (Short «v10»)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v9»)]; Var (Short «v8»)];
                                   Var (Short «v7»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [App Opapp [Var (Short «link»); Var (Short «v11»)]; Var (Short «v12»)];
                                      Var (Short «v6»)];
                                   Con (SOME (Short «Bin»))
                                     [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                      Var (Short «v1»)]]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «bin»); Var (Short «v11»)]; Var (Short «v12»)];
                                   Con (SOME (Short «Bin»))
                                     [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                      Var (Short «v6»)]];
                                Con (SOME (Short «Bin»))
                                  [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                   Var (Short «v1»)]])))])]))))] «link» -/
def link_v : v :=
  Recclosure (merge_env SetProg_env_16 (merge_env MapProg_env_74 init_env)) [((mlit "link"),(mlit "v11"), ast.Fun (mlit "v12") (ast.Fun (mlit "v13") (ast.Fun (mlit "v14") (ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmin")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v14"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmax")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v10"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v7"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "bin")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])))])]))))] (mlit "link")
/- HOL4: SetProg_env_17 = write «link» link_v SetProg_env_16 -/
def SetProg_env_17 : sem_env v :=
  write (mlit "link") link_v SetProg_env_16
/- HOL4: link2_v =
  Recclosure (merge_env SetProg_env_17 (merge_env MapProg_env_74 init_env))
    [(«link2»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Short «Tip»)) [],Var (Short «v11»));
            (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
             Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «Tip»)) [],
                 Con (SOME (Short «Bin»))
                   [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]);
                (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                 If
                   (App (Test (Compare Lt) IntT)
                      [App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v5»)]; Var (Short «v10»)])
                   (App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v9»)]; Var (Short «v8»)];
                          App Opapp
                            [App Opapp
                               [Var (Short «link2»);
                                Con (SOME (Short «Bin»))
                                  [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                   Var (Short «v1»)]]; Var (Short «v7»)]]; Var (Short «v6»)])
                   (If
                      (App (Test (Compare Lt) IntT)
                         [App (Arith Mul IntT) [Var (Short «delta»); Var (Short «v10»)]; Var (Short «v5»)])
                      (App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                             Var (Short «v2»)];
                          App Opapp
                            [App Opapp [Var (Short «link2»); Var (Short «v1»)];
                             Con (SOME (Short «Bin»))
                               [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                Var (Short «v6»)]]])
                      (App Opapp
                         [App Opapp
                            [Var (Short «glue»);
                             Con (SOME (Short «Bin»))
                               [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                Var (Short «v1»)]];
                          Con (SOME (Short «Bin»))
                            [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]])))])]))]
    «link2» -/
def link2_v : v :=
  Recclosure (merge_env SetProg_env_17 (merge_env MapProg_env_74 init_env)) [((mlit "link2"),(mlit "v11"), ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v11"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v10"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v7"))]], ast.Var (Short (mlit "v6"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "glue")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]])))])]))] (mlit "link2")
/- HOL4: SetProg_env_18 = write «link2» link2_v SetProg_env_17 -/
def SetProg_env_18 : sem_env v :=
  write (mlit "link2") link2_v SetProg_env_17
/- HOL4: filterlt_help_v =
  Recclosure (merge_env SetProg_env_18 (merge_env MapProg_env_74 init_env))
    [(«filterlt_help»,«v7»,
      Fun «v6»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v6»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «link»); Var (Short «v4»)]; Var (Short «v3»)];
                          Var (Short «v2»)];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «filterlt_help»); Var (Short «v7»)]; Var (Short «v6»)];
                          Var (Short «v1»)]]); (Pcon (SOME (Short «Equal»)) [],Var (Short «v2»));
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «filterlt_help»); Var (Short «v7»)]; Var (Short «v6»)];
                       Var (Short «v2»)])])])))] «filterlt_help» -/
def filterlt_help_v : v :=
  Recclosure (merge_env SetProg_env_18 (merge_env MapProg_env_74 init_env)) [((mlit "filterlt_help"),(mlit "v7"), ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Var (Short (mlit "v2"))), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))])])])))] (mlit "filterlt_help")
/- HOL4: SetProg_env_19 = write «filterlt_help» filterlt_help_v SetProg_env_18 -/
def SetProg_env_19 : sem_env v :=
  write (mlit "filterlt_help") filterlt_help_v SetProg_env_18
/- HOL4: filterlt_v =
  Closure (merge_env SetProg_env_19 (merge_env MapProg_env_74 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «filterlt_help»); Var (Short «v2»)]; Var (Short «v1»)];
                  Var (Short «v4»)])]))) -/
def filterlt_v : v :=
  Closure (merge_env SetProg_env_19 (merge_env MapProg_env_74 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))])])))
/- HOL4: SetProg_env_20 = write «filterlt» filterlt_v SetProg_env_19 -/
def SetProg_env_20 : sem_env v :=
  write (mlit "filterlt") filterlt_v SetProg_env_19
/- HOL4: filtergt_help_v =
  Recclosure (merge_env SetProg_env_20 (merge_env MapProg_env_74 init_env))
    [(«filtergt_help»,«v7»,
      Fun «v6»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «link»); Var (Short «v4»)]; Var (Short «v3»)];
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «filtergt_help»); Var (Short «v7»)]; Var (Short «v6»)];
                             Var (Short «v2»)]]; Var (Short «v1»)]); (Pcon (SOME (Short «Equal»)) [],Var (Short «v1»));
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «filtergt_help»); Var (Short «v7»)]; Var (Short «v6»)];
                       Var (Short «v1»)])])])))] «filtergt_help» -/
def filtergt_help_v : v :=
  Recclosure (merge_env SetProg_env_20 (merge_env MapProg_env_74 init_env)) [((mlit "filtergt_help"),(mlit "v7"), ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "filtergt_help")
/- HOL4: SetProg_env_21 = write «filtergt_help» filtergt_help_v SetProg_env_20 -/
def SetProg_env_21 : sem_env v :=
  write (mlit "filtergt_help") filtergt_help_v SetProg_env_20
/- HOL4: filtergt_v =
  Closure (merge_env SetProg_env_21 (merge_env MapProg_env_74 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «filtergt_help»); Var (Short «v2»)]; Var (Short «v1»)];
                  Var (Short «v4»)])]))) -/
def filtergt_v : v :=
  Closure (merge_env SetProg_env_21 (merge_env MapProg_env_74 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))])])))
/- HOL4: SetProg_env_22 = write «filtergt» filtergt_v SetProg_env_21 -/
def SetProg_env_22 : sem_env v :=
  write (mlit "filtergt") filtergt_v SetProg_env_21
/- HOL4: insertr_v =
  Recclosure (merge_env SetProg_env_22 (merge_env MapProg_env_74 init_env))
    [(«insertr»,«v6»,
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
                                  [App Opapp [App Opapp [Var (Short «insertr»); Var (Short «v6»)]; Var (Short «v7»)];
                                   Var (Short «v9»)]; Var (Short «v2»)]]; Var (Short «v1»)]);
                      (Pcon (SOME (Short «Equal»)) [],
                       Con (SOME (Short «Bin»))
                         [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]);
                      (Pcon (SOME (Short «Greater»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                             Var (Short «v2»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «insertr»); Var (Short «v6»)]; Var (Short «v7»)];
                                Var (Short «v9»)]; Var (Short «v1»)]])])]))))] «insertr» -/
def insertr_v : v :=
  Recclosure (merge_env SetProg_env_22 (merge_env MapProg_env_74 init_env)) [((mlit "insertr"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))]])])]))))] (mlit "insertr")
/- HOL4: SetProg_env_23 = write «insertr» insertr_v SetProg_env_22 -/
def SetProg_env_23 : sem_env v :=
  write (mlit "insertr") insertr_v SetProg_env_22
/- HOL4: hedgeunion_v =
  Recclosure (merge_env SetProg_env_23 (merge_env MapProg_env_74 init_env))
    [(«hedgeunion»,«v21»,
      Fun «v22»
        (Fun «v23»
           (Fun «v24»
              (Fun «v25»
                 (Mat (Var (Short «v25»))
                    [(Pcon (SOME (Short «Tip»)) [],Var (Short «v24»));
                     (Pcon (SOME (Short «Bin»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                      Mat (Var (Short «v24»))
                        [(Pcon (SOME (Short «Tip»)) [],
                          App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «link»); Var (Short «v19»)]; Var (Short «v18»)];
                                App Opapp
                                  [App Opapp [App Opapp [Var (Short «filtergt»); Var (Short «v21»)]; Var (Short «v22»)];
                                   Var (Short «v17»)]];
                             App Opapp
                               [App Opapp [App Opapp [Var (Short «filterlt»); Var (Short «v21»)]; Var (Short «v23»)];
                                Var (Short «v16»)]]);
                         (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                          Mat (Var (Short «v17»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Mat (Var (Short «v16»))
                                [(Pcon (SOME (Short «Tip»)) [],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «insertr»); Var (Short «v21»)]; Var (Short «v19»)];
                                        Var (Short «v18»)];
                                     Con (SOME (Short «Bin»))
                                       [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
                                        Var (Short «v11»)]]);
                                 (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [App Opapp [Var (Short «link»); Var (Short «v14»)]; Var (Short «v13»)];
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «hedgeunion»); Var (Short «v21»)];
                                                    Var (Short «v22»)]; Con (SOME (Short «Some»)) [Var (Short «v14»)]];
                                              Var (Short «v12»)];
                                           App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «trim»); Var (Short «v21»)];
                                                    Var (Short «v22»)]; Con (SOME (Short «Some»)) [Var (Short «v14»)]];
                                              Con (SOME (Short «Bin»))
                                                [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                                 Con (SOME (Short «Tip»)) [];
                                                 Con (SOME (Short «Bin»))
                                                   [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
                                                    Var (Short «v2»); Var (Short «v1»)]]]]];
                                     App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «hedgeunion»); Var (Short «v21»)];
                                                 Con (SOME (Short «Some»)) [Var (Short «v14»)]]; Var (Short «v23»)];
                                           Var (Short «v11»)];
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «trim»); Var (Short «v21»)];
                                                 Con (SOME (Short «Some»)) [Var (Short «v14»)]]; Var (Short «v23»)];
                                           Con (SOME (Short «Bin»))
                                             [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                              Con (SOME (Short «Tip»)) [];
                                              Con (SOME (Short «Bin»))
                                                [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                                 Var (Short «v1»)]]]]])]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                              App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «link»); Var (Short «v14»)]; Var (Short «v13»)];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «hedgeunion»); Var (Short «v21»)];
                                                Var (Short «v22»)]; Con (SOME (Short «Some»)) [Var (Short «v14»)]];
                                          Var (Short «v12»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «trim»); Var (Short «v21»)]; Var (Short «v22»)];
                                             Con (SOME (Short «Some»)) [Var (Short «v14»)]];
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                             Con (SOME (Short «Bin»))
                                               [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                                Var (Short «v6»)]; Var (Short «v16»)]]]];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «hedgeunion»); Var (Short «v21»)];
                                             Con (SOME (Short «Some»)) [Var (Short «v14»)]]; Var (Short «v23»)];
                                       Var (Short «v11»)];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «trim»); Var (Short «v21»)];
                                             Con (SOME (Short «Some»)) [Var (Short «v14»)]]; Var (Short «v23»)];
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                             Var (Short «v6»)]; Var (Short «v16»)]]]])])])])))))] «hedgeunion» -/
def hedgeunion_v : v :=
  Recclosure (merge_env SetProg_env_23 (merge_env MapProg_env_74 init_env)) [((mlit "hedgeunion"),(mlit "v21"), ast.Fun (mlit "v22") (ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v24"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v24"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v18"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v17"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v16"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v12"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v11"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v12"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v16"))]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v11"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v16"))]]]])])])])))))] (mlit "hedgeunion")
/- HOL4: SetProg_env_24 = write «hedgeunion» hedgeunion_v SetProg_env_23 -/
def SetProg_env_24 : sem_env v :=
  write (mlit "hedgeunion") hedgeunion_v SetProg_env_23
/- HOL4: lookup_1_v =
  Recclosure (merge_env SetProg_env_24 (merge_env MapProg_env_74 init_env))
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
def lookup_1_v : v :=
  Recclosure (merge_env SetProg_env_24 (merge_env MapProg_env_74 init_env)) [((mlit "lookup"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "lookup")
/- HOL4: SetProg_env_25 = write «lookup» lookup_1_v SetProg_env_24 -/
def SetProg_env_25 : sem_env v :=
  write (mlit "lookup") lookup_1_v SetProg_env_24
/- HOL4: hedgeunionwithkey_v =
  Recclosure (merge_env SetProg_env_25 (merge_env MapProg_env_74 init_env))
    [(«hedgeunionwithkey»,«v21»,
      Fun «v22»
        (Fun «v23»
           (Fun «v24»
              (Fun «v25»
                 (Fun «v26»
                    (Mat
                       (Con NONE
                          [Var (Short «v22»);
                           Con NONE
                             [Var (Short «v23»);
                              Con NONE [Var (Short «v24»); Con NONE [Var (Short «v25»); Var (Short «v26»)]]]])
                       [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                         Mat (Var (Short «v19»))
                           [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                             Mat (Var (Short «v17»))
                               [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                 Mat (Var (Short «v15»))
                                   [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                     Mat (Var (Short «v13»))
                                       [(Pcon (SOME (Short «Tip»)) [],Var (Short «v14»));
                                        (Pcon (SOME (Short «Bin»))
                                           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                                         Mat (Var (Short «v14»))
                                           [(Pcon (SOME (Short «Tip»)) [],
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «link»); Var (Short «v11»)];
                                                      Var (Short «v10»)];
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «filtergt»); Var (Short «v21»)];
                                                         Var (Short «v18»)]; Var (Short «v9»)]];
                                                App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «filterlt»); Var (Short «v21»)];
                                                      Var (Short «v16»)]; Var (Short «v8»)]]);
                                            (Pcon (SOME (Short «Bin»))
                                               [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                                             Let (SOME «v1»)
                                               (Mat
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «lookup»); Var (Short «v21»)];
                                                         Var (Short «v6»)];
                                                      Con (SOME (Short «Bin»))
                                                        [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
                                                         Var (Short «v9»); Var (Short «v8»)]])
                                                  [(Pcon (SOME (Short «None»)) [],Var (Short «v5»));
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                                    App Opapp
                                                      [App Opapp
                                                         [App Opapp [Var (Short «v20»); Var (Short «v6»)];
                                                          Var (Short «v5»)]; Var (Short «v2»)])])
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «link»); Var (Short «v6»)];
                                                         Var (Short «v1»)];
                                                      App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «hedgeunionwithkey»);
                                                                        Var (Short «v21»)]; Var (Short «v20»)];
                                                                  Var (Short «v18»)];
                                                               Con (SOME (Short «Some»)) [Var (Short «v6»)]];
                                                            Var (Short «v4»)];
                                                         App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp [Var (Short «trim»); Var (Short «v21»)];
                                                                  Var (Short «v18»)];
                                                               Con (SOME (Short «Some»)) [Var (Short «v6»)]];
                                                            Con (SOME (Short «Bin»))
                                                              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
                                                               Var (Short «v9»); Var (Short «v8»)]]]];
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «hedgeunionwithkey»); Var (Short «v21»)];
                                                                  Var (Short «v20»)];
                                                               Con (SOME (Short «Some»)) [Var (Short «v6»)]];
                                                            Var (Short «v16»)]; Var (Short «v3»)];
                                                      App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp [Var (Short «trim»); Var (Short «v21»)];
                                                               Con (SOME (Short «Some»)) [Var (Short «v6»)]];
                                                            Var (Short «v16»)];
                                                         Con (SOME (Short «Bin»))
                                                           [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
                                                            Var (Short «v9»); Var (Short «v8»)]]]]))])])])])])]))))))]
    «hedgeunionwithkey» -/
def hedgeunionwithkey_v : v :=
  Recclosure (merge_env SetProg_env_25 (merge_env MapProg_env_74 init_env)) [((mlit "hedgeunionwithkey"),(mlit "v21"), ast.Fun (mlit "v22") (ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Fun (mlit "v26") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v22")), ast.Con none [ast.Var (Short (mlit "v23")), ast.Con none [ast.Var (Short (mlit "v24")), ast.Con none [ast.Var (Short (mlit "v25")), ast.Var (Short (mlit "v26"))]]]]) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v14"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v9"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v8"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v1")) (ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))])]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunionwithkey")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v4"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunionwithkey")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v20"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]]]))])])])])])]))))))] (mlit "hedgeunionwithkey")
/- HOL4: SetProg_env_26 = write «hedgeunionwithkey» hedgeunionwithkey_v SetProg_env_25 -/
def SetProg_env_26 : sem_env v :=
  write (mlit "hedgeunionwithkey") hedgeunionwithkey_v SetProg_env_25
/- HOL4: splitlookup_v =
  Recclosure (merge_env SetProg_env_26 (merge_env MapProg_env_74 init_env))
    [(«splitlookup»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Short «Tip»)) [],
                Con NONE
                  [Con (SOME (Short «Tip»)) []; Con NONE [Con (SOME (Short «None»)) []; Con (SOME (Short «Tip»)) []]]);
               (Pcon (SOME (Short «Bin»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                Mat (App Opapp [App Opapp [Var (Short «v18»); Var (Short «v19»)]; Var (Short «v16»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    Let (SOME «v6»)
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «splitlookup»); Var (Short «v18»)]; Var (Short «v19»)];
                          Var (Short «v14»)])
                      (Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           Mat (Var (Short «v4»))
                             [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                               Let (SOME «v1»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [App Opapp [Var (Short «link»); Var (Short «v16»)]; Var (Short «v15»)];
                                        Var (Short «v2»)]; Var (Short «v13»)])
                                 (Con NONE [Var (Short «v5»); Con NONE [Var (Short «v3»); Var (Short «v1»)]]))])]));
                   (Pcon (SOME (Short «Equal»)) [],
                    Con NONE
                      [Var (Short «v14»); Con NONE [Con (SOME (Short «Some»)) [Var (Short «v15»)]; Var (Short «v13»)]]);
                   (Pcon (SOME (Short «Greater»)) [],
                    Let (SOME «v12»)
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «splitlookup»); Var (Short «v18»)]; Var (Short «v19»)];
                          Var (Short «v13»)])
                      (Mat (Var (Short «v12»))
                         [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                           Mat (Var (Short «v10»))
                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                               Let (SOME «v7»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [App Opapp [Var (Short «link»); Var (Short «v16»)]; Var (Short «v15»)];
                                        Var (Short «v14»)]; Var (Short «v11»)])
                                 (Con NONE [Var (Short «v7»); Con NONE [Var (Short «v9»); Var (Short «v8»)]]))])]))])])))]
    «splitlookup» -/
def splitlookup_v : v :=
  Recclosure (merge_env SetProg_env_26 (merge_env MapProg_env_74 init_env)) [((mlit "splitlookup"),(mlit "v18"), ast.Fun (mlit "v19") (ast.Fun (mlit "v20") (ast.Mat (ast.Var (Short (mlit "v20"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con none [ast.Con (some (Short (mlit "Tip"))) [], ast.Con none [ast.Con (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v16"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Let (some (mlit "v6")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v14"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v13"))]) (ast.Con none [ast.Var (Short (mlit "v5")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]]))])])), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con none [ast.Var (Short (mlit "v14")), ast.Con none [ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v13"))]]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Let (some (mlit "v12")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v13"))]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Let (some (mlit "v7")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v11"))]) (ast.Con none [ast.Var (Short (mlit "v7")), ast.Con none [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]))])]))])])))] (mlit "splitlookup")
/- HOL4: SetProg_env_27 = write «splitlookup» splitlookup_v SetProg_env_26 -/
def SetProg_env_27 : sem_env v :=
  write (mlit "splitlookup") splitlookup_v SetProg_env_26
/- HOL4: submap'_v =
  Recclosure (merge_env SetProg_env_27 (merge_env MapProg_env_74 init_env))
    [(«submap'»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Fun «v21»
              (Mat (Con NONE [Var (Short «v20»); Var (Short «v21»)])
                 [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                   Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                       Mat (Var (Short «v16»))
                         [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                           Mat
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «splitlookup»); Var (Short «v18»)]; Var (Short «v14»)];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                    Var (Short «v6»)]])
                             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                               Mat (Var (Short «v4»))
                                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                   Mat (Var (Short «v3»))
                                     [(Pcon (SOME (Short «None»)) [],
                                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                       Log Andalso
                                         (Log Andalso
                                            (App Opapp
                                               [App Opapp [Var (Short «v19»); Var (Short «v13»)]; Var (Short «v1»)])
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «submap'»); Var (Short «v18»)];
                                                      Var (Short «v19»)]; Var (Short «v12»)]; Var (Short «v5»)]))
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «submap'»); Var (Short «v18»)];
                                                   Var (Short «v19»)]; Var (Short «v11»)]; Var (Short «v2»)]))])])])])])]))))]
    «submap'» -/
def submap'_v : v :=
  Recclosure (merge_env SetProg_env_27 (merge_env MapProg_env_74 init_env)) [((mlit "submap'"),(mlit "v18"), ast.Fun (mlit "v19") (ast.Fun (mlit "v20") (ast.Fun (mlit "v21") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v21"))]) [(ast.Pcon none [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v14"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Log Andalso (ast.Log Andalso (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v13"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v5"))])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v2"))]))])])])])])]))))] (mlit "submap'")
/- HOL4: SetProg_env_28 = write «submap'» submap'_v SetProg_env_27 -/
def SetProg_env_28 : sem_env v :=
  write (mlit "submap'") submap'_v SetProg_env_27
/- HOL4: null_1_v =
  Closure (merge_env SetProg_env_28 (merge_env MapProg_env_74 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def null_1_v : v :=
  Closure (merge_env SetProg_env_28 (merge_env MapProg_env_74 init_env)) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: SetProg_env_29 = write «null» null_1_v SetProg_env_28 -/
def SetProg_env_29 : sem_env v :=
  write (mlit "null") null_1_v SetProg_env_28
/- HOL4: member_1_v =
  Recclosure (merge_env SetProg_env_29 (merge_env MapProg_env_74 init_env))
    [(«member»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «member»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v2»)]);
                   (Pcon (SOME (Short «Equal»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «member»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v1»)])])])))] «member» -/
def member_1_v : v :=
  Recclosure (merge_env SetProg_env_29 (merge_env MapProg_env_74 init_env)) [((mlit "member"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "member")
/- HOL4: SetProg_env_30 = write «member» member_1_v SetProg_env_29 -/
def SetProg_env_30 : sem_env v :=
  write (mlit "member") member_1_v SetProg_env_29
/- HOL4: SetProg_env_31 = write «empty» empty_1_v SetProg_env_30 -/
def SetProg_env_31 : sem_env v :=
  write (mlit "empty") empty_1_v SetProg_env_30
/- HOL4: insert_1_v =
  Recclosure (merge_env SetProg_env_31 (merge_env MapProg_env_74 init_env))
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
def insert_1_v : v :=
  Recclosure (merge_env SetProg_env_31 (merge_env MapProg_env_74 init_env)) [((mlit "insert"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))]])])]))))] (mlit "insert")
/- HOL4: SetProg_env_32 = write «insert» insert_1_v SetProg_env_31 -/
def SetProg_env_32 : sem_env v :=
  write (mlit "insert") insert_1_v SetProg_env_31
/- HOL4: delete_1_v =
  Recclosure (merge_env SetProg_env_32 (merge_env MapProg_env_74 init_env))
    [(«delete»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «delete»); Var (Short «v6»)]; Var (Short «v7»)];
                             Var (Short «v2»)]]; Var (Short «v1»)]);
                   (Pcon (SOME (Short «Equal»)) [],
                    App Opapp [App Opapp [Var (Short «glue»); Var (Short «v2»)]; Var (Short «v1»)]);
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «balancel»); Var (Short «v4»)]; Var (Short «v3»)];
                          Var (Short «v2»)];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «delete»); Var (Short «v6»)]; Var (Short «v7»)];
                          Var (Short «v1»)]])])])))] «delete» -/
def delete_1_v : v :=
  Recclosure (merge_env SetProg_env_32 (merge_env MapProg_env_74 init_env)) [((mlit "delete"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "glue")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]])])])))] (mlit "delete")
/- HOL4: SetProg_env_33 = write «delete» delete_1_v SetProg_env_32 -/
def SetProg_env_33 : sem_env v :=
  write (mlit "delete") delete_1_v SetProg_env_32
/- HOL4: union_1_v =
  Closure (merge_env SetProg_env_33 (merge_env MapProg_env_74 init_env)) «v11»
    (Fun «v12»
       (Fun «v13»
          (Mat (Var (Short «v12»))
             [(Pcon (SOME (Short «Tip»)) [],Var (Short «v13»));
              (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
               Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «Tip»)) [],
                   Con (SOME (Short «Bin»))
                     [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]);
                  (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «hedgeunion»); Var (Short «v11»)]; Con (SOME (Short «None»)) []];
                            Con (SOME (Short «None»)) []];
                         Con (SOME (Short «Bin»))
                           [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]];
                      Con (SOME (Short «Bin»))
                        [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])])]))) -/
def union_1_v : v :=
  Closure (merge_env SetProg_env_33 (merge_env MapProg_env_74 init_env)) (mlit "v11") (ast.Fun (mlit "v12") (ast.Fun (mlit "v13") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v13"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])])))
/- HOL4: SetProg_env_34 = write «union» union_1_v SetProg_env_33 -/
def SetProg_env_34 : sem_env v :=
  write (mlit "union") union_1_v SetProg_env_33
/- HOL4: foldrwithkey_v =
  Recclosure (merge_env SetProg_env_34 (merge_env MapProg_env_74 init_env))
    [(«foldrWithKey»,«v6»,
      Fun «v8»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Tip»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «foldrWithKey»); Var (Short «v6»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»)];
                         App Opapp
                           [App Opapp [App Opapp [Var (Short «foldrWithKey»); Var (Short «v6»)]; Var (Short «v8»)];
                            Var (Short «v1»)]]]; Var (Short «v2»)])])))] «foldrWithKey» -/
def foldrwithkey_v : v :=
  Recclosure (merge_env SetProg_env_34 (merge_env MapProg_env_74 init_env)) [((mlit "foldrWithKey"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v8"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Var (Short (mlit "v6"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v1"))]]], ast.Var (Short (mlit "v2"))])])))] (mlit "foldrWithKey")
/- HOL4: SetProg_env_35 = write «foldrWithKey» foldrwithkey_v SetProg_env_34 -/
def SetProg_env_35 : sem_env v :=
  write (mlit "foldrWithKey") foldrwithkey_v SetProg_env_34
/- HOL4: toasclist_v =
  Closure (merge_env SetProg_env_35 (merge_env MapProg_env_74 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «foldrWithKey»);
              Fun «v3»
                (Fun «v2»
                   (Fun «v1» (Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])))];
           Con (SOME (Short «[]»)) []]; Var (Short «v4»)]) -/
def toasclist_v : v :=
  Closure (merge_env SetProg_env_35 (merge_env MapProg_env_74 init_env)) (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v4"))])
/- HOL4: SetProg_env_36 = write «toAscList» toasclist_v SetProg_env_35 -/
def SetProg_env_36 : sem_env v :=
  write (mlit "toAscList") toasclist_v SetProg_env_35
/- HOL4: compare_1_v =
  Closure (merge_env SetProg_env_36 (merge_env MapProg_env_74 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (App Opapp
                [App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «compare»));
                       App Opapp [App Opapp [Var (Long «Pair» (Short «compare»)); Var (Short «v1»)]; Var (Short «v2»)]];
                    App Opapp [Var (Short «toAscList»); Var (Short «v3»)]];
                 App Opapp [Var (Short «toAscList»); Var (Short «v4»)]])))) -/
def compare_1_v : v :=
  Closure (merge_env SetProg_env_36 (merge_env MapProg_env_74 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "compare"))), ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Pair") (Short (mlit "compare"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "v3"))]], ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "v4"))]]))))
/- HOL4: SetProg_env_37 = write «compare» compare_1_v SetProg_env_36 -/
def SetProg_env_37 : sem_env v :=
  write (mlit "compare") compare_1_v SetProg_env_36
/- HOL4: issubmapofby_v =
  Closure (merge_env SetProg_env_37 (merge_env MapProg_env_74 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Log Andalso
                (App (Test (Compare Leq) IntT)
                   [App Opapp [Var (Short «size»); Var (Short «v3»)]; App Opapp [Var (Short «size»); Var (Short «v4»)]])
                (App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «submap'»); Var (Short «v1»)]; Var (Short «v2»)];
                       Var (Short «v3»)]; Var (Short «v4»)]))))) -/
def issubmapofby_v : v :=
  Closure (merge_env SetProg_env_37 (merge_env MapProg_env_74 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))])))))
/- HOL4: SetProg_env_38 = write «isSubmapOfBy» issubmapofby_v SetProg_env_37 -/
def SetProg_env_38 : sem_env v :=
  write (mlit "isSubmapOfBy") issubmapofby_v SetProg_env_37
/- HOL4: issubmapof_v =
  Closure (merge_env SetProg_env_38 (merge_env MapProg_env_74 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [Var (Short «isSubmapOfBy»); Var (Short «v3»)];
                    Fun «v2» (Fun «v1» (App Equality [Var (Short «v2»); Var (Short «v1»)]))]; Var (Short «v4»)];
              Var (Short «v5»)]))) -/
def issubmapof_v : v :=
  Closure (merge_env SetProg_env_38 (merge_env MapProg_env_74 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubmapOfBy")), ast.Var (Short (mlit "v3"))], ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))])))
/- HOL4: SetProg_env_39 = write «isSubmapOf» issubmapof_v SetProg_env_38 -/
def SetProg_env_39 : sem_env v :=
  write (mlit "isSubmapOf") issubmapof_v SetProg_env_38
/- HOL4: fromlist_v =
  Closure (merge_env SetProg_env_39 (merge_env MapProg_env_74 init_env)) «v5»
    (Fun «v6»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Long «List» (Short «foldr»));
                 Fun «v4»
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Fun «v1»
                          (App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v5»)]; Var (Short «v3»)];
                                 Var (Short «v2»)]; Var (Short «v1»)]))])]; Var (Short «empty»)]; Var (Short «v6»)])) -/
def fromlist_v : v :=
  Closure (merge_env SetProg_env_39 (merge_env MapProg_env_74 init_env)) (mlit "v5") (ast.Fun (mlit "v6") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "foldr"))), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))])], ast.Var (Short (mlit "empty"))], ast.Var (Short (mlit "v6"))]))
/- HOL4: SetProg_env_40 = write «fromList» fromlist_v SetProg_env_39 -/
def SetProg_env_40 : sem_env v :=
  write (mlit "fromList") fromlist_v SetProg_env_39
/- HOL4: filterwithkey_v =
  Recclosure (merge_env SetProg_env_40 (merge_env MapProg_env_74 init_env))
    [(«filterWithKey»,«v8»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
            (Pcon (SOME (Short «Bin»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
             Let (SOME «v2») (App Opapp [App Opapp [Var (Short «filterWithKey»); Var (Short «v8»)]; Var (Short «v4»)])
               (Let (SOME «v1»)
                  (App Opapp [App Opapp [Var (Short «filterWithKey»); Var (Short «v8»)]; Var (Short «v3»)])
                  (If (App Opapp [App Opapp [Var (Short «v8»); Var (Short «v6»)]; Var (Short «v5»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «link»); Var (Short «v6»)]; Var (Short «v5»)];
                            Var (Short «v2»)]; Var (Short «v1»)])
                     (App Opapp [App Opapp [Var (Short «link2»); Var (Short «v2»)]; Var (Short «v1»)]))))]))]
    «filterWithKey» -/
def filterwithkey_v : v :=
  Recclosure (merge_env SetProg_env_40 (merge_env MapProg_env_74 init_env)) [((mlit "filterWithKey"),(mlit "v8"), ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))))]))] (mlit "filterWithKey")
/- HOL4: SetProg_env_41 = write «filterWithKey» filterwithkey_v SetProg_env_40 -/
def SetProg_env_41 : sem_env v :=
  write (mlit "filterWithKey") filterwithkey_v SetProg_env_40
/- HOL4: every_1_v =
  Recclosure (merge_env SetProg_env_41 (merge_env MapProg_env_74 init_env))
    [(«all»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
             If (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»)])
               (If (App Opapp [App Opapp [Var (Short «all»); Var (Short «v6»)]; Var (Short «v2»)])
                  (If (App Opapp [App Opapp [Var (Short «all»); Var (Short «v6»)]; Var (Short «v1»)])
                     (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                     (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                  (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
               (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))]))] «all» -/
def every_1_v : v :=
  Recclosure (merge_env SetProg_env_41 (merge_env MapProg_env_74 init_env)) [((mlit "all"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]))]))] (mlit "all")
/- HOL4: SetProg_env_42 = write «all» every_1_v SetProg_env_41 -/
def SetProg_env_42 : sem_env v :=
  write (mlit "all") every_1_v SetProg_env_41
/- HOL4: exists_1_v =
  Recclosure (merge_env SetProg_env_42 (merge_env MapProg_env_74 init_env))
    [(«exists»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
             If (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»)])
               (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
               (If (App Opapp [App Opapp [Var (Short «exists»); Var (Short «v6»)]; Var (Short «v2»)])
                  (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                  (If (App Opapp [App Opapp [Var (Short «exists»); Var (Short «v6»)]; Var (Short «v1»)])
                     (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                     (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))))]))] «exists» -/
def exists_1_v : v :=
  Recclosure (merge_env SetProg_env_42 (merge_env MapProg_env_74 init_env)) [((mlit "exists"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]))))]))] (mlit "exists")
/- HOL4: SetProg_env_43 = write «exists» exists_1_v SetProg_env_42 -/
def SetProg_env_43 : sem_env v :=
  write (mlit "exists") exists_1_v SetProg_env_42
/- HOL4: singleton_1_v_0 =
  Closure (merge_env empty_env (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env))))
    «v1»
    (Fun «v2»
       (Con (SOME (Short «Set»))
          [Var (Short «v1»); App Opapp [App Opapp [Var (Short «singleton»); Var (Short «v2»)]; Con NONE []]])) -/
def singleton_1_v_0 : v :=
  Closure (merge_env empty_env (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v2"))], ast.Con none []]]))
/- HOL4: SetProg_env_44 = write «singleton» singleton_1_v_0 empty_env -/
def SetProg_env_44 : sem_env v :=
  write (mlit "singleton") singleton_1_v_0 empty_env
/- HOL4: member_1_v_0 =
  Closure
    (merge_env SetProg_env_44 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v4»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «member»); Var (Short «v2»)]; Var (Short «v4»)]; Var (Short «v1»)])])) -/
def member_1_v_0 : v :=
  Closure (merge_env SetProg_env_44 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: SetProg_env_45 = write «member» member_1_v_0 SetProg_env_44 -/
def SetProg_env_45 : sem_env v :=
  write (mlit "member") member_1_v_0 SetProg_env_44
/- HOL4: delete_1_v_0 =
  Closure
    (merge_env SetProg_env_45 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v4»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Set»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «delete»); Var (Short «v2»)]; Var (Short «v4»)]; Var (Short «v1»)]])])) -/
def delete_1_v_0 : v :=
  Closure (merge_env SetProg_env_45 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: SetProg_env_46 = write «delete» delete_1_v_0 SetProg_env_45 -/
def SetProg_env_46 : sem_env v :=
  write (mlit "delete") delete_1_v_0 SetProg_env_45
/- HOL4: union_1_v_0 =
  Closure
    (merge_env SetProg_env_46 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Set»))
                  [Var (Short «v4»);
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «union»); Var (Short «v4»)]; Var (Short «v3»)]; Var (Short «v1»)]])])])) -/
def union_1_v_0 : v :=
  Closure (merge_env SetProg_env_46 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "union")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])])]))
/- HOL4: SetProg_env_47 = write «union» union_1_v_0 SetProg_env_46 -/
def SetProg_env_47 : sem_env v :=
  write (mlit "union") union_1_v_0 SetProg_env_46
/- HOL4: issubset_v =
  Closure
    (merge_env SetProg_env_47 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «isSubmapOf»); Var (Short «v4»)]; Var (Short «v3»)];
                   Var (Short «v1»)])])])) -/
def issubset_v : v :=
  Closure (merge_env SetProg_env_47 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubmapOf")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])])]))
/- HOL4: SetProg_env_48 = write «isSubset» issubset_v SetProg_env_47 -/
def SetProg_env_48 : sem_env v :=
  write (mlit "isSubset") issubset_v SetProg_env_47
/- HOL4: compare_1_v_0 =
  Closure
    (merge_env SetProg_env_48 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v8»
    (Fun «v7»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «compare»); Var (Short «v6»)];
                         Fun «v2» (Fun «v1» (Con (SOME (Short «Equal»)) []))]; Var (Short «v5»)]; Var (Short «v3»)])])])) -/
def compare_1_v_0 : v :=
  Closure (merge_env SetProg_env_48 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "compare")), ast.Var (Short (mlit "v6"))], ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.Con (some (Short (mlit "Equal"))) []))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))])])]))
/- HOL4: SetProg_env_49 = write «compare» compare_1_v_0 SetProg_env_48 -/
def SetProg_env_49 : sem_env v :=
  write (mlit "compare") compare_1_v_0 SetProg_env_48
/- HOL4: all_1_v =
  Closure
    (merge_env SetProg_env_49 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
            App Opapp
              [App Opapp [Var (Short «all»); Fun «v2» (Fun «v1» (App Opapp [Var (Short «v5»); Var (Short «v2»)]))];
               Var (Short «v3»)])])) -/
def all_1_v : v :=
  Closure (merge_env SetProg_env_49 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]))], ast.Var (Short (mlit "v3"))])]))
/- HOL4: SetProg_env_50 = write «all» all_1_v SetProg_env_49 -/
def SetProg_env_50 : sem_env v :=
  write (mlit "all") all_1_v SetProg_env_49
/- HOL4: exists_1_v_0 =
  Closure
    (merge_env SetProg_env_50 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
            App Opapp
              [App Opapp [Var (Short «exists»); Fun «v2» (Fun «v1» (App Opapp [Var (Short «v5»); Var (Short «v2»)]))];
               Var (Short «v3»)])])) -/
def exists_1_v_0 : v :=
  Closure (merge_env SetProg_env_50 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]))], ast.Var (Short (mlit "v3"))])]))
/- HOL4: SetProg_env_51 = write «exists» exists_1_v_0 SetProg_env_50 -/
def SetProg_env_51 : sem_env v :=
  write (mlit "exists") exists_1_v_0 SetProg_env_50
/- HOL4: translate_1_v =
  Closure
    (merge_env SetProg_env_51 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v7»
    (Fun «v6»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
               Con (SOME (Short «Set»))
                 [Var (Short «v6»);
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [Var (Short «foldrWithKey»);
                           Fun «v3»
                             (Fun «v2»
                                (Fun «v1»
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «insert»); Var (Short «v6»)];
                                             App Opapp [Var (Short «v7»); Var (Short «v3»)]]; Con NONE []];
                                       Var (Short «v1»)])))]; Var (Short «empty»)]; Var (Short «v4»)]])]))) -/
def translate_1_v : v :=
  Closure (merge_env SetProg_env_51 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v7") (ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v6")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v3"))]], ast.Con none []], ast.Var (Short (mlit "v1"))])))], ast.Var (Short (mlit "empty"))], ast.Var (Short (mlit "v4"))]])])))
/- HOL4: SetProg_env_52 = write «translate» translate_1_v SetProg_env_51 -/
def SetProg_env_52 : sem_env v :=
  write (mlit "translate") translate_1_v SetProg_env_51
/- HOL4: map_1_v =
  Closure
    (merge_env SetProg_env_52 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «translate»); Var (Short «v3»)]; Var (Short «v2»)];
               Con (SOME (Short «Set»)) [Var (Short «v2»); Var (Short «v1»)]])])) -/
def map_1_v : v :=
  Closure (merge_env SetProg_env_52 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "translate")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: SetProg_env_53 = write «map» map_1_v SetProg_env_52 -/
def SetProg_env_53 : sem_env v :=
  write (mlit "map") map_1_v SetProg_env_52
/- HOL4: filter_1_v =
  Closure
    (merge_env SetProg_env_53 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v4»; Pvar «v3»],
            Con (SOME (Short «Set»))
              [Var (Short «v4»);
               App Opapp
                 [App Opapp
                    [Var (Short «filterWithKey»); Fun «v2» (Fun «v1» (App Opapp [Var (Short «v5»); Var (Short «v2»)]))];
                  Var (Short «v3»)]])])) -/
def filter_1_v : v :=
  Closure (merge_env SetProg_env_53 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]))], ast.Var (Short (mlit "v3"))]])]))
/- HOL4: SetProg_env_54 = write «filter» filter_1_v SetProg_env_53 -/
def SetProg_env_54 : sem_env v :=
  write (mlit "filter") filter_1_v SetProg_env_53
/- HOL4: fromlist_v_0 =
  Closure
    (merge_env SetProg_env_54 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v3»
    (Fun «v4»
       (Con (SOME (Short «Set»))
          [Var (Short «v3»);
           App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «foldl_1»);
                    Fun «v2»
                      (Fun «v1»
                         (App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v3»)]; Var (Short «v1»)];
                                Con NONE []]; Var (Short «v2»)]))]; Var (Short «empty»)]; Var (Short «v4»)]])) -/
def fromlist_v_0 : v :=
  Closure (merge_env SetProg_env_54 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v3")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_1")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Con none []], ast.Var (Short (mlit "v2"))]))], ast.Var (Short (mlit "empty"))], ast.Var (Short (mlit "v4"))]]))
/- HOL4: SetProg_env_55 = write «fromList» fromlist_v_0 SetProg_env_54 -/
def SetProg_env_55 : sem_env v :=
  write (mlit "fromList") fromlist_v_0 SetProg_env_54
/- HOL4: tolist_v =
  Closure
    (merge_env SetProg_env_55 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
         App Opapp
           [App Opapp
              [App Opapp
                 [Var (Short «foldrWithKey»);
                  Fun «v3» (Fun «v2» (Fun «v1» (Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v1»)])))];
               Con (SOME (Short «[]»)) []]; Var (Short «v4»)])]) -/
def tolist_v : v :=
  Closure (merge_env SetProg_env_55 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))])))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v4"))])])
/- HOL4: SetProg_env_56 = write «toList» tolist_v SetProg_env_55 -/
def SetProg_env_56 : sem_env v :=
  write (mlit "toList") tolist_v SetProg_env_55
/- HOL4: null_1_v_0 =
  Closure
    (merge_env SetProg_env_56 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «null»); Var (Short «v1»)])]) -/
def null_1_v_0 : v :=
  Closure (merge_env SetProg_env_56 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "null")), ast.Var (Short (mlit "v1"))])])
/- HOL4: SetProg_env_57 = write «null» null_1_v_0 SetProg_env_56 -/
def SetProg_env_57 : sem_env v :=
  write (mlit "null") null_1_v_0 SetProg_env_56
/- HOL4: size_1_v_0 =
  Closure
    (merge_env SetProg_env_57 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «size»); Var (Short «v1»)])]) -/
def size_1_v_0 : v :=
  Closure (merge_env SetProg_env_57 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v1"))])])
/- HOL4: SetProg_env_58 = write «size» size_1_v_0 SetProg_env_57 -/
def SetProg_env_58 : sem_env v :=
  write (mlit "size") size_1_v_0 SetProg_env_57
/- HOL4: fold_v =
  Closure
    (merge_env SetProg_env_58 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v7»
    (Fun «v6»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
               App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «foldrWithKey»);
                        Fun «v3»
                          (Fun «v2»
                             (Fun «v1» (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v3»)]; Var (Short «v1»)])))];
                     Var (Short «v6»)]; Var (Short «v4»)])]))) -/
def fold_v : v :=
  Closure (merge_env SetProg_env_58 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v7") (ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))])])))
/- HOL4: SetProg_env_59 = write «fold» fold_v SetProg_env_58 -/
def SetProg_env_59 : sem_env v :=
  write (mlit "fold") fold_v SetProg_env_58
/- HOL4: empty_1_v_0 =
  Closure
    (merge_env SetProg_env_59 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v1»
    (Con (SOME (Short «Set»)) [Var (Short «v1»); Var (Short «empty»)]) -/
def empty_1_v_0 : v :=
  Closure (merge_env SetProg_env_59 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "empty"))])
/- HOL4: SetProg_env_60 = write «empty» empty_1_v_0 SetProg_env_59 -/
def SetProg_env_60 : sem_env v :=
  write (mlit "empty") empty_1_v_0 SetProg_env_59
/- HOL4: insert_1_v_0 =
  Closure
    (merge_env SetProg_env_60 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) «v4»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Set»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Set»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v2»)]; Var (Short «v4»)]; Con NONE []];
                  Var (Short «v1»)]])])) -/
def insert_1_v_0 : v :=
  Closure (merge_env SetProg_env_60 (merge_env empty_env (merge_env SetProg_env_43 (merge_env MapProg_env_74 init_env)))) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Set"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Set"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.Con none []], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: SetProg_env_61 = write «insert» insert_1_v_0 SetProg_env_60 -/
def SetProg_env_61 : sem_env v :=
  write (mlit "insert") insert_1_v_0 SetProg_env_60
/- HOL4: SetProg_env_62 = write_mod «Set» SetProg_env_61 empty_env -/
def SetProg_env_62 : sem_env v :=
  write_mod (mlit "Set") SetProg_env_61 empty_env
/- HOL4: SetProg_env_63 = merge_env SetProg_env_62 MapProg_env_74 -/
def SetProg_env_63 : sem_env v :=
  merge_env SetProg_env_62 MapProg_env_74
/- HOL4: ∀ffi po.
    SetProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def SetProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 12, next_exn_stamp := 5, ptr_eq_oracle := empty_po x.2}
/- HOL4: ∀ffi po.
    SetProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ratio_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def SetProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 12, next_exn_stamp := 5, ptr_eq_oracle := ratio_po x.2}
/- HOL4: ∀ffi po.
    SetProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := delta_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def SetProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 12, next_exn_stamp := 5, ptr_eq_oracle := delta_po x.2}
/- HOL4: ∀ffi po.
    SetProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := empty_1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def SetProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 12, next_exn_stamp := 5, ptr_eq_oracle := empty_1_po x.2}

private structure TemporaryCode where
  temp_union_1_code : ast.exp
  temp_trim_code : ast.exp
  temp_translate_1_code : ast.exp
  temp_tolist_code : ast.exp
  temp_toasclist_code : ast.exp
  temp_size_1_code : ast.exp
  temp_singleton_1_code : ast.exp
  temp_ratio_code : ast.exp
  temp_null_1_code : ast.exp
  temp_member_1_code : ast.exp
  temp_map_1_code : ast.exp
  temp_issubset_code : ast.exp
  temp_issubmapofby_code : ast.exp
  temp_issubmapof_code : ast.exp
  temp_insert_1_code : ast.exp
  temp_glue_code : ast.exp
  temp_fromlist_code : ast.exp
  temp_fold_code : ast.exp
  temp_filterlt_code : ast.exp
  temp_filtergt_code : ast.exp
  temp_filter_1_code : ast.exp
  temp_exists_1_code : ast.exp
  temp_empty_1_code : ast.exp
  temp_delta_code : ast.exp
  temp_delete_1_code : ast.exp
  temp_compare_1_code : ast.exp
  temp_bin_code : ast.exp
  temp_balancer_code : ast.exp
  temp_balancel_code : ast.exp
  temp_all_1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: SetProg$@temp____union_1_code____ : exp -/
def temp_union_1_code : ast.exp := temporaryCode.temp_union_1_code
/- HOL4: SetProg$@temp____trim_code____ : exp -/
def temp_trim_code : ast.exp := temporaryCode.temp_trim_code
/- HOL4: SetProg$@temp____translate_1_code____ : exp -/
def temp_translate_1_code : ast.exp := temporaryCode.temp_translate_1_code
/- HOL4: SetProg$@temp____tolist_code____ : exp -/
def temp_tolist_code : ast.exp := temporaryCode.temp_tolist_code
/- HOL4: SetProg$@temp____toasclist_code____ : exp -/
def temp_toasclist_code : ast.exp := temporaryCode.temp_toasclist_code
/- HOL4: SetProg$@temp____size_1_code____ : exp -/
def temp_size_1_code : ast.exp := temporaryCode.temp_size_1_code
/- HOL4: SetProg$@temp____singleton_1_code____ : exp -/
def temp_singleton_1_code : ast.exp := temporaryCode.temp_singleton_1_code
/- HOL4: SetProg$@temp____ratio_code____ : exp -/
def temp_ratio_code : ast.exp := temporaryCode.temp_ratio_code
/- HOL4: SetProg$@temp____null_1_code____ : exp -/
def temp_null_1_code : ast.exp := temporaryCode.temp_null_1_code
/- HOL4: SetProg$@temp____member_1_code____ : exp -/
def temp_member_1_code : ast.exp := temporaryCode.temp_member_1_code
/- HOL4: SetProg$@temp____map_1_code____ : exp -/
def temp_map_1_code : ast.exp := temporaryCode.temp_map_1_code
/- HOL4: SetProg$@temp____issubset_code____ : exp -/
def temp_issubset_code : ast.exp := temporaryCode.temp_issubset_code
/- HOL4: SetProg$@temp____issubmapofby_code____ : exp -/
def temp_issubmapofby_code : ast.exp := temporaryCode.temp_issubmapofby_code
/- HOL4: SetProg$@temp____issubmapof_code____ : exp -/
def temp_issubmapof_code : ast.exp := temporaryCode.temp_issubmapof_code
/- HOL4: SetProg$@temp____insert_1_code____ : exp -/
def temp_insert_1_code : ast.exp := temporaryCode.temp_insert_1_code
/- HOL4: SetProg$@temp____glue_code____ : exp -/
def temp_glue_code : ast.exp := temporaryCode.temp_glue_code
/- HOL4: SetProg$@temp____fromlist_code____ : exp -/
def temp_fromlist_code : ast.exp := temporaryCode.temp_fromlist_code
/- HOL4: SetProg$@temp____fold_code____ : exp -/
def temp_fold_code : ast.exp := temporaryCode.temp_fold_code
/- HOL4: SetProg$@temp____filterlt_code____ : exp -/
def temp_filterlt_code : ast.exp := temporaryCode.temp_filterlt_code
/- HOL4: SetProg$@temp____filtergt_code____ : exp -/
def temp_filtergt_code : ast.exp := temporaryCode.temp_filtergt_code
/- HOL4: SetProg$@temp____filter_1_code____ : exp -/
def temp_filter_1_code : ast.exp := temporaryCode.temp_filter_1_code
/- HOL4: SetProg$@temp____exists_1_code____ : exp -/
def temp_exists_1_code : ast.exp := temporaryCode.temp_exists_1_code
/- HOL4: SetProg$@temp____empty_1_code____ : exp -/
def temp_empty_1_code : ast.exp := temporaryCode.temp_empty_1_code
/- HOL4: SetProg$@temp____delta_code____ : exp -/
def temp_delta_code : ast.exp := temporaryCode.temp_delta_code
/- HOL4: SetProg$@temp____delete_1_code____ : exp -/
def temp_delete_1_code : ast.exp := temporaryCode.temp_delete_1_code
/- HOL4: SetProg$@temp____compare_1_code____ : exp -/
def temp_compare_1_code : ast.exp := temporaryCode.temp_compare_1_code
/- HOL4: SetProg$@temp____bin_code____ : exp -/
def temp_bin_code : ast.exp := temporaryCode.temp_bin_code
/- HOL4: SetProg$@temp____balancer_code____ : exp -/
def temp_balancer_code : ast.exp := temporaryCode.temp_balancer_code
/- HOL4: SetProg$@temp____balancel_code____ : exp -/
def temp_balancel_code : ast.exp := temporaryCode.temp_balancel_code
/- HOL4: SetProg$@temp____all_1_code____ : exp -/
def temp_all_1_code : ast.exp := temporaryCode.temp_all_1_code


/- HOL4: !m. m ≠ Tip ⇒ deletefindmax_side m -/
theorem deleteFindmax_side_thm : ∀ m : Tree α β, m ≠ Tip → deletefindmax_side m := by
  exact fun _ h => h

/- HOL4: !m. m ≠ Tip ⇒ deletefindmin_side m -/
theorem deleteFindmin_side_thm : ∀ m : Tree α β, m ≠ Tip → deletefindmin_side m := by
  exact fun _ h => h

/- HOL4: !m n. glue_side m n -/
theorem glue_side_thm : ∀ m n : Tree α β, glue_side m n := by
  intro l r hl hr
  split <;> assumption

end SetProg
