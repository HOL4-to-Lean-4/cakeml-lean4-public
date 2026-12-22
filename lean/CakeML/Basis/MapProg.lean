import CakeML.Translator.MlTranslator
import CakeML.Basis.ArrayProg
import CakeML.Basis.Pure.Mlmap

noncomputable section
open Classical
namespace MapProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ArrayProg balanced_map std_prelude CharProg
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
/- HOL4: BALANCED_MAP_TYPE a b empty empty_v -/
def empty_v := Conv (some (TypeStamp (mlit "Tip") 9 0)) []
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: (∀t_'k_v t_'w_v. BALANCED_MAP_v t_'k_v t_'w_v Tip = Conv (SOME (TypeStamp «Tip» 9 0)) []) ∧
  ∀t_'k_v t_'w_v n k v b b0.
    BALANCED_MAP_v t_'k_v t_'w_v (Bin n k v b b0) =
    Conv (SOME (TypeStamp «Bin» 9 1))
      [NUM_v n; t_'k_v k; t_'w_v v; BALANCED_MAP_v t_'k_v t_'w_v b; BALANCED_MAP_v t_'k_v t_'w_v b0] -/
def BALANCED_MAP_v (a : α → v) (b : β → v) : Tree α β → v
  | .Tip => Conv (some (TypeStamp (mlit "Tip") 9 0)) []
  | .Bin n k x l r => Conv (some (TypeStamp (mlit "Bin") 9 1)) [NUM_v n,a k,b x,BALANCED_MAP_v a b l,BALANCED_MAP_v a b r]
/- HOL4: (∀k w v. BALANCED_MAP_TYPE k w Tip v ⇔ v = Conv (SOME (TypeStamp «Tip» 9 0)) []) ∧
  ∀k w x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_ v.
    BALANCED_MAP_TYPE k w (Bin x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Bin» 9 1)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ NUM x_5_x2_1_ v1_1 ∧ k x_4_x2_2_ v1_2 ∧
      w x_3_x2_3_ v1_3 ∧ BALANCED_MAP_TYPE k w x_2_x2_4_ v1_4 ∧ BALANCED_MAP_TYPE k w x_1_x2_5_ v1_5 -/
def BALANCED_MAP_TYPE (a : α → v → Prop) (b : β → v → Prop) : Tree α β → v → Prop
  | .Tip,w => w = Conv (some (TypeStamp (mlit "Tip") 9 0)) []
  | .Bin n k x l r,w => ∃ i j u y z, w = Conv (some (TypeStamp (mlit "Bin") 9 1)) [i,j,u,y,z] ∧ NUM n i ∧ a k j ∧ b x u ∧ BALANCED_MAP_TYPE a b l y ∧ BALANCED_MAP_TYPE a b r z
/- HOL4: ∀a b x_2_x1_1_ x_1_x1_2_ v.
    MAP_TYPE a b (Map x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Map» 10 0)) [v1_1; v1_2] ∧ (a --> a --> ORDERING_TYPE) x_2_x1_1_ v1_1 ∧
      BALANCED_MAP_TYPE a b x_1_x1_2_ v1_2 -/
def MAP_TYPE (a : α → v → Prop) (b : β → v → Prop) (m : mlmap.map α β) (w : v) :=
  ∃ x y, w = Conv (some (TypeStamp (mlit "Map") 10 0)) [x,y] ∧ Arrow a (Arrow a ORDERING_TYPE) m.cmp x ∧ BALANCED_MAP_TYPE a b m.tree y
/- HOL4: ∀t_'a_v t_'b_v f b.
    MAP_v t_'a_v t_'b_v (Map f b) =
    Conv (SOME (TypeStamp «Map» 10 0)) [DUMMY_TYPE_REP_v f; BALANCED_MAP_v t_'a_v t_'b_v b] -/
def MAP_v (a : α → v) (b : β → v) (m : mlmap.map α β) :=
  Conv (some (TypeStamp (mlit "Map") 10 0)) [DUMMY_TYPE_REP_v m.cmp,BALANCED_MAP_v a b m.tree]
/- HOL4: ∀cmp a b f v. FMAP_TYPE cmp a b f v ⇔ ∃m. map_ok m ∧ to_fmap m = f ∧ MAP_TYPE a b m v ∧ cmp_of m = cmp -/
def FMAP_TYPE (cmp : C α) (a : α → v → Prop) (b : β → v → Prop) (f : fmap α β) (w : v) :=
  ∃ m, mlmap.map_ok m ∧ mlmap.to_fmap m = f ∧ MAP_TYPE a b m w ∧ mlmap.cmp_of m = cmp
/- HOL4: MapProg_env = write_cons «Bin» (5,TypeStamp «Bin» 9 1) (write_cons «Tip» (0,TypeStamp «Tip» 9 0) ArrayProg_env_52) -/
def MapProg_env : sem_env v :=
  write_cons (mlit "Bin") (5,TypeStamp (mlit "Bin") 9 1) (write_cons (mlit "Tip") (0,TypeStamp (mlit "Tip") 9 0) ArrayProg_env_52)
/- HOL4: MapProg_env_0 = write_cons «Map» (2,TypeStamp «Map» 10 0) MapProg_env -/
def MapProg_env_0 : sem_env v :=
  write_cons (mlit "Map") (2,TypeStamp (mlit "Map") 10 0) MapProg_env
/- HOL4: size_1_v =
  Closure (merge_env empty_env (merge_env MapProg_env_0 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def size_1_v : v :=
  Closure (merge_env empty_env (merge_env MapProg_env_0 init_env)) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v5")))])
/- HOL4: MapProg_env_1 = write «size» size_1_v empty_env -/
def MapProg_env_1 : sem_env v :=
  write (mlit "size") size_1_v empty_env
/- HOL4: singleton_v =
  Closure (merge_env MapProg_env_1 (merge_env MapProg_env_0 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Bin»))
          [Lit (IntLit 1); Var (Short «v1»); Var (Short «v2»); Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []])) -/
def singleton_v : v :=
  Closure (merge_env MapProg_env_1 (merge_env MapProg_env_0 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]))
/- HOL4: MapProg_env_2 = write «singleton» singleton_v MapProg_env_1 -/
def MapProg_env_2 : sem_env v :=
  write (mlit "singleton") singleton_v MapProg_env_1
/- HOL4: MapProg_env_3 = write «ratio» ratio_v MapProg_env_2 -/
def MapProg_env_3 : sem_env v :=
  write (mlit "ratio") ratio_v MapProg_env_2
/- HOL4: MapProg_env_4 = write «delta» delta_v MapProg_env_3 -/
def MapProg_env_4 : sem_env v :=
  write (mlit "delta") delta_v MapProg_env_3
/- HOL4: balancel_v =
  Closure (merge_env MapProg_env_4 (merge_env MapProg_env_0 init_env)) «v41»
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
  Closure (merge_env MapProg_env_4 (merge_env MapProg_env_0 init_env)) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v20"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Tip"))) []]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Tip"))) []]]))])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v40")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v35"))]]) (ast.Mat (ast.Var (Short (mlit "v37"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v36"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v25")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v30"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v36")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v24")), ast.Var (Short (mlit "v23")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v30"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v22"))]], ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v35"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v21"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Var (Short (mlit "v21")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: MapProg_env_5 = write «balancel» balancel_v MapProg_env_4 -/
def MapProg_env_5 : sem_env v :=
  write (mlit "balancel") balancel_v MapProg_env_4
/- HOL4: balancer_v =
  Closure (merge_env MapProg_env_5 (merge_env MapProg_env_0 init_env)) «v41»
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
  Closure (merge_env MapProg_env_5 (merge_env MapProg_env_0 init_env)) (mlit "v41") (ast.Fun (mlit "v42") (ast.Fun (mlit "v43") (ast.Fun (mlit "v44") (ast.Mat (ast.Var (Short (mlit "v43"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 3), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v15")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v10"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v12"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Tip"))) [], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v10"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]]))])])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v40"), ast.Pvar (mlit "v39"), ast.Pvar (mlit "v38"), ast.Pvar (mlit "v37"), ast.Pvar (mlit "v36")], ast.Mat (ast.Var (Short (mlit "v44"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v35"), ast.Pvar (mlit "v34"), ast.Pvar (mlit "v33"), ast.Pvar (mlit "v32"), ast.Pvar (mlit "v31")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v35")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v40"))]]) (ast.Mat (ast.Var (Short (mlit "v32"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v30"), ast.Pvar (mlit "v29"), ast.Pvar (mlit "v28"), ast.Pvar (mlit "v27"), ast.Pvar (mlit "v26")], ast.Mat (ast.Var (Short (mlit "v31"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v30")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "ratio")), ast.Var (Short (mlit "v25"))]]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v30"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v32"))], ast.Var (Short (mlit "v31"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v29")), ast.Var (Short (mlit "v28")), ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v27"))]], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Var (Short (mlit "v27"))], ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v25"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v26"))]], ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v26")), ast.Var (Short (mlit "v31"))]]))])]) (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v40"))], ast.Var (Short (mlit "v35"))], ast.Var (Short (mlit "v41")), ast.Var (Short (mlit "v42")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v40")), ast.Var (Short (mlit "v39")), ast.Var (Short (mlit "v38")), ast.Var (Short (mlit "v37")), ast.Var (Short (mlit "v36"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v35")), ast.Var (Short (mlit "v34")), ast.Var (Short (mlit "v33")), ast.Var (Short (mlit "v32")), ast.Var (Short (mlit "v31"))]]))])]))))
/- HOL4: MapProg_env_6 = write «balancer» balancer_v MapProg_env_5 -/
def MapProg_env_6 : sem_env v :=
  write (mlit "balancer") balancer_v MapProg_env_5
/- HOL4: deletefindmax_v =
  Recclosure (merge_env MapProg_env_6 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_6 (merge_env MapProg_env_0 init_env)) [((mlit "deletefindmax"),(mlit "v14"), ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Raise (ast.Con (some (Short (mlit "Bind"))) []), ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Con none [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmax")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v1"))]])]))])])] (mlit "deletefindmax")
/- HOL4: MapProg_env_7 = write «deletefindmax» deletefindmax_v MapProg_env_6 -/
def MapProg_env_7 : sem_env v :=
  write (mlit "deletefindmax") deletefindmax_v MapProg_env_6
/- HOL4: deletefindmin_v =
  Recclosure (merge_env MapProg_env_7 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_7 (merge_env MapProg_env_0 init_env)) [((mlit "deletefindmin"),(mlit "v14"), ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Raise (ast.Con (some (Short (mlit "Bind"))) []), ast.Con (some (Short (mlit "Tip"))) []]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con none [ast.Con none [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmin")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v9"))]])]))])])] (mlit "deletefindmin")
/- HOL4: MapProg_env_8 = write «deletefindmin» deletefindmin_v MapProg_env_7 -/
def MapProg_env_8 : sem_env v :=
  write (mlit "deletefindmin") deletefindmin_v MapProg_env_7
/- HOL4: glue_v =
  Closure (merge_env MapProg_env_8 (merge_env MapProg_env_0 init_env)) «v23»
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
  Closure (merge_env MapProg_env_8 (merge_env MapProg_env_0 init_env)) (mlit "v23") (ast.Fun (mlit "v24") (ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v24"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21"), ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")], ast.Mat (ast.Var (Short (mlit "v24"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]]) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmax")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.App Opapp [ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]))], ast.Var (Short (mlit "v4"))])])) (ast.Let (some (mlit "v12")) (ast.App Opapp [ast.Var (Short (mlit "deletefindmin")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13"))]]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.App Opapp [ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Fun (mlit "v7") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18"))]], ast.Var (Short (mlit "v7"))]))], ast.Var (Short (mlit "v10"))])])))])]))
/- HOL4: MapProg_env_9 = write «glue» glue_v MapProg_env_8 -/
def MapProg_env_9 : sem_env v :=
  write (mlit "glue") glue_v MapProg_env_8
/- HOL4: trim_help_greater_v =
  Recclosure (merge_env MapProg_env_9 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_9 (merge_env MapProg_env_0 init_env)) [((mlit "trim_help_greater"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Less"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_greater")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))])))] (mlit "trim_help_greater")
/- HOL4: MapProg_env_10 = write «trim_help_greater» trim_help_greater_v MapProg_env_9 -/
def MapProg_env_10 : sem_env v :=
  write (mlit "trim_help_greater") trim_help_greater_v MapProg_env_9
/- HOL4: trim_help_lesser_v =
  Recclosure (merge_env MapProg_env_10 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_10 (merge_env MapProg_env_0 init_env)) [((mlit "trim_help_lesser"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Greater"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_lesser")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))])))] (mlit "trim_help_lesser")
/- HOL4: MapProg_env_11 = write «trim_help_lesser» trim_help_lesser_v MapProg_env_10 -/
def MapProg_env_11 : sem_env v :=
  write (mlit "trim_help_lesser") trim_help_lesser_v MapProg_env_10
/- HOL4: trim_help_middle_v =
  Recclosure (merge_env MapProg_env_11 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_11 (merge_env MapProg_env_0 init_env)) [((mlit "trim_help_middle"),(mlit "v10"), ast.Fun (mlit "v8") (ast.Fun (mlit "v11") (ast.Fun (mlit "v9") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v9"))]) [(ast.Pcon none [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Less"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v1"))]) (ast.If (ast.Log Orelse (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Greater"))) []]) (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Equal"))) []])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])]))))] (mlit "trim_help_middle")
/- HOL4: MapProg_env_12 = write «trim_help_middle» trim_help_middle_v MapProg_env_11 -/
def MapProg_env_12 : sem_env v :=
  write (mlit "trim_help_middle") trim_help_middle_v MapProg_env_11
/- HOL4: trim_v =
  Closure (merge_env MapProg_env_12 (merge_env MapProg_env_0 init_env)) «v4»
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
  Closure (merge_env MapProg_env_12 (merge_env MapProg_env_0 init_env)) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_lesser")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v7"))])]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_greater")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim_help_middle")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))])])]))))
/- HOL4: MapProg_env_13 = write «trim» trim_v MapProg_env_12 -/
def MapProg_env_13 : sem_env v :=
  write (mlit "trim") trim_v MapProg_env_12
/- HOL4: insertmin_v =
  Recclosure (merge_env MapProg_env_13 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_13 (merge_env MapProg_env_0 init_env)) [((mlit "insertmin"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmin")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])])))] (mlit "insertmin")
/- HOL4: MapProg_env_14 = write «insertmin» insertmin_v MapProg_env_13 -/
def MapProg_env_14 : sem_env v :=
  write (mlit "insertmin") insertmin_v MapProg_env_13
/- HOL4: insertmax_v =
  Recclosure (merge_env MapProg_env_14 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_14 (merge_env MapProg_env_0 init_env)) [((mlit "insertmax"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmax")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v1"))]])])))] (mlit "insertmax")
/- HOL4: MapProg_env_15 = write «insertmax» insertmax_v MapProg_env_14 -/
def MapProg_env_15 : sem_env v :=
  write (mlit "insertmax") insertmax_v MapProg_env_14
/- HOL4: bin_v =
  Closure (merge_env MapProg_env_15 (merge_env MapProg_env_0 init_env)) «v1»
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
  Closure (merge_env MapProg_env_15 (merge_env MapProg_env_0 init_env)) (mlit "v1") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Bin"))) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v3"))]], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]))))
/- HOL4: MapProg_env_16 = write «bin» bin_v MapProg_env_15 -/
def MapProg_env_16 : sem_env v :=
  write (mlit "bin") bin_v MapProg_env_15
/- HOL4: link_v =
  Recclosure (merge_env MapProg_env_16 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_16 (merge_env MapProg_env_0 init_env)) [((mlit "link"),(mlit "v11"), ast.Fun (mlit "v12") (ast.Fun (mlit "v13") (ast.Fun (mlit "v14") (ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmin")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v14"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertmax")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v10"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v7"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "bin")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])))])]))))] (mlit "link")
/- HOL4: MapProg_env_17 = write «link» link_v MapProg_env_16 -/
def MapProg_env_17 : sem_env v :=
  write (mlit "link") link_v MapProg_env_16
/- HOL4: link2_v =
  Recclosure (merge_env MapProg_env_17 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_17 (merge_env MapProg_env_0 init_env)) [((mlit "link2"),(mlit "v11"), ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v11"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v10"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v7"))]], ast.Var (Short (mlit "v6"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "delta")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "glue")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]])))])]))] (mlit "link2")
/- HOL4: MapProg_env_18 = write «link2» link2_v MapProg_env_17 -/
def MapProg_env_18 : sem_env v :=
  write (mlit "link2") link2_v MapProg_env_17
/- HOL4: filterlt_help_v =
  Recclosure (merge_env MapProg_env_18 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_18 (merge_env MapProg_env_0 init_env)) [((mlit "filterlt_help"),(mlit "v7"), ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Var (Short (mlit "v2"))), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))])])])))] (mlit "filterlt_help")
/- HOL4: MapProg_env_19 = write «filterlt_help» filterlt_help_v MapProg_env_18 -/
def MapProg_env_19 : sem_env v :=
  write (mlit "filterlt_help") filterlt_help_v MapProg_env_18
/- HOL4: filterlt_v =
  Closure (merge_env MapProg_env_19 (merge_env MapProg_env_0 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «filterlt_help»); Var (Short «v2»)]; Var (Short «v1»)];
                  Var (Short «v4»)])]))) -/
def filterlt_v : v :=
  Closure (merge_env MapProg_env_19 (merge_env MapProg_env_0 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt_help")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))])])))
/- HOL4: MapProg_env_20 = write «filterlt» filterlt_v MapProg_env_19 -/
def MapProg_env_20 : sem_env v :=
  write (mlit "filterlt") filterlt_v MapProg_env_19
/- HOL4: filtergt_help_v =
  Recclosure (merge_env MapProg_env_20 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_20 (merge_env MapProg_env_0 init_env)) [((mlit "filtergt_help"),(mlit "v7"), ast.Fun (mlit "v6") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "filtergt_help")
/- HOL4: MapProg_env_21 = write «filtergt_help» filtergt_help_v MapProg_env_20 -/
def MapProg_env_21 : sem_env v :=
  write (mlit "filtergt_help") filtergt_help_v MapProg_env_20
/- HOL4: filtergt_v =
  Closure (merge_env MapProg_env_21 (merge_env MapProg_env_0 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «filtergt_help»); Var (Short «v2»)]; Var (Short «v1»)];
                  Var (Short «v4»)])]))) -/
def filtergt_v : v :=
  Closure (merge_env MapProg_env_21 (merge_env MapProg_env_0 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt_help")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))])])))
/- HOL4: MapProg_env_22 = write «filtergt» filtergt_v MapProg_env_21 -/
def MapProg_env_22 : sem_env v :=
  write (mlit "filtergt") filtergt_v MapProg_env_21
/- HOL4: insertr_v =
  Recclosure (merge_env MapProg_env_22 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_22 (merge_env MapProg_env_0 init_env)) [((mlit "insertr"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))]])])]))))] (mlit "insertr")
/- HOL4: MapProg_env_23 = write «insertr» insertr_v MapProg_env_22 -/
def MapProg_env_23 : sem_env v :=
  write (mlit "insertr") insertr_v MapProg_env_22
/- HOL4: hedgeunion_v =
  Recclosure (merge_env MapProg_env_23 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_23 (merge_env MapProg_env_0 init_env)) [((mlit "hedgeunion"),(mlit "v21"), ast.Fun (mlit "v22") (ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v24"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v24"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v18"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v17"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v16"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertr")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v12"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v11"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]]])]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v13"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v12"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v22"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v16"))]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v11"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v14"))]], ast.Var (Short (mlit "v23"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v16"))]]]])])])])))))] (mlit "hedgeunion")
/- HOL4: MapProg_env_24 = write «hedgeunion» hedgeunion_v MapProg_env_23 -/
def MapProg_env_24 : sem_env v :=
  write (mlit "hedgeunion") hedgeunion_v MapProg_env_23
/- HOL4: lookup_1_v =
  Recclosure (merge_env MapProg_env_24 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_24 (merge_env MapProg_env_0 init_env)) [((mlit "lookup"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "lookup")
/- HOL4: MapProg_env_25 = write «lookup» lookup_1_v MapProg_env_24 -/
def MapProg_env_25 : sem_env v :=
  write (mlit "lookup") lookup_1_v MapProg_env_24
/- HOL4: hedgeunionwithkey_v =
  Recclosure (merge_env MapProg_env_25 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_25 (merge_env MapProg_env_0 init_env)) [((mlit "hedgeunionwithkey"),(mlit "v21"), ast.Fun (mlit "v22") (ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Fun (mlit "v26") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v22")), ast.Con none [ast.Var (Short (mlit "v23")), ast.Con none [ast.Var (Short (mlit "v24")), ast.Con none [ast.Var (Short (mlit "v25")), ast.Var (Short (mlit "v26"))]]]]) [(ast.Pcon none [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon none [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon none [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v14"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filtergt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v9"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterlt")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v8"))]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v1")) (ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))])]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunionwithkey")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v4"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v18"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunionwithkey")), ast.Var (Short (mlit "v21"))], ast.Var (Short (mlit "v20"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "trim")), ast.Var (Short (mlit "v21"))], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]]]))])])])])])]))))))] (mlit "hedgeunionwithkey")
/- HOL4: MapProg_env_26 = write «hedgeunionwithkey» hedgeunionwithkey_v MapProg_env_25 -/
def MapProg_env_26 : sem_env v :=
  write (mlit "hedgeunionwithkey") hedgeunionwithkey_v MapProg_env_25
/- HOL4: splitlookup_v =
  Recclosure (merge_env MapProg_env_26 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_26 (merge_env MapProg_env_0 init_env)) [((mlit "splitlookup"),(mlit "v18"), ast.Fun (mlit "v19") (ast.Fun (mlit "v20") (ast.Mat (ast.Var (Short (mlit "v20"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con none [ast.Con (some (Short (mlit "Tip"))) [], ast.Con none [ast.Con (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "Tip"))) []]]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v16"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Let (some (mlit "v6")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v14"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v13"))]) (ast.Con none [ast.Var (Short (mlit "v5")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]]))])])), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con none [ast.Var (Short (mlit "v14")), ast.Con none [ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v13"))]]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Let (some (mlit "v12")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v13"))]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon none [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Let (some (mlit "v7")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v14"))], ast.Var (Short (mlit "v11"))]) (ast.Con none [ast.Var (Short (mlit "v7")), ast.Con none [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))]]))])]))])])))] (mlit "splitlookup")
/- HOL4: MapProg_env_27 = write «splitlookup» splitlookup_v MapProg_env_26 -/
def MapProg_env_27 : sem_env v :=
  write (mlit "splitlookup") splitlookup_v MapProg_env_26
/- HOL4: submap'_v =
  Recclosure (merge_env MapProg_env_27 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_27 (merge_env MapProg_env_0 init_env)) [((mlit "submap'"),(mlit "v18"), ast.Fun (mlit "v19") (ast.Fun (mlit "v20") (ast.Fun (mlit "v21") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v21"))]) [(ast.Pcon none [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitlookup")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v14"))], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]]) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Log Andalso (ast.Log Andalso (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v19")), ast.Var (Short (mlit "v13"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v5"))])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v19"))], ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v2"))]))])])])])])]))))] (mlit "submap'")
/- HOL4: MapProg_env_28 = write «submap'» submap'_v MapProg_env_27 -/
def MapProg_env_28 : sem_env v :=
  write (mlit "submap'") submap'_v MapProg_env_27
/- HOL4: null_1_v =
  Closure (merge_env MapProg_env_28 (merge_env MapProg_env_0 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def null_1_v : v :=
  Closure (merge_env MapProg_env_28 (merge_env MapProg_env_0 init_env)) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: MapProg_env_29 = write «null» null_1_v MapProg_env_28 -/
def MapProg_env_29 : sem_env v :=
  write (mlit "null") null_1_v MapProg_env_28
/- HOL4: member_1_v =
  Recclosure (merge_env MapProg_env_29 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_29 (merge_env MapProg_env_0 init_env)) [((mlit "member"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Equal"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))])])])))] (mlit "member")
/- HOL4: MapProg_env_30 = write «member» member_1_v MapProg_env_29 -/
def MapProg_env_30 : sem_env v :=
  write (mlit "member") member_1_v MapProg_env_29
/- HOL4: MapProg_env_31 = write «empty» empty_v MapProg_env_30 -/
def MapProg_env_31 : sem_env v :=
  write (mlit "empty") empty_v MapProg_env_30
/- HOL4: insert_v =
  Recclosure (merge_env MapProg_env_31 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_31 (merge_env MapProg_env_0 init_env)) [((mlit "insert"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))]])])]))))] (mlit "insert")
/- HOL4: MapProg_env_32 = write «insert» insert_v MapProg_env_31 -/
def MapProg_env_32 : sem_env v :=
  write (mlit "insert") insert_v MapProg_env_31
/- HOL4: delete_1_v =
  Recclosure (merge_env MapProg_env_32 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_32 (merge_env MapProg_env_0 init_env)) [((mlit "delete"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancer")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "glue")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "balancel")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]])])])))] (mlit "delete")
/- HOL4: MapProg_env_33 = write «delete» delete_1_v MapProg_env_32 -/
def MapProg_env_33 : sem_env v :=
  write (mlit "delete") delete_1_v MapProg_env_32
/- HOL4: union_v =
  Closure (merge_env MapProg_env_33 (merge_env MapProg_env_0 init_env)) «v11»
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
def union_v : v :=
  Closure (merge_env MapProg_env_33 (merge_env MapProg_env_0 init_env)) (mlit "v11") (ast.Fun (mlit "v12") (ast.Fun (mlit "v13") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v13"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunion")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])])))
/- HOL4: MapProg_env_34 = write «union» union_v MapProg_env_33 -/
def MapProg_env_34 : sem_env v :=
  write (mlit "union") union_v MapProg_env_33
/- HOL4: unionwithkey_v =
  Closure (merge_env MapProg_env_34 (merge_env MapProg_env_0 init_env)) «v15»
    (Fun «v16»
       (Fun «v17»
          (Fun «v18»
             (Mat (Con NONE [Var (Short «v16»); Con NONE [Var (Short «v17»); Var (Short «v18»)]])
                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                  Mat (Var (Short «v13»))
                    [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                      Mat (Var (Short «v12»))
                        [(Pcon (SOME (Short «Tip»)) [],Var (Short «v11»));
                         (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                          Mat (Var (Short «v11»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                 Var (Short «v6»)]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «hedgeunionwithkey»); Var (Short «v15»)];
                                             Var (Short «v14»)]; Con (SOME (Short «None»)) []];
                                       Con (SOME (Short «None»)) []];
                                    Con (SOME (Short «Bin»))
                                      [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                       Var (Short «v6»)]];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                    Var (Short «v1»)]])])])])])))) -/
def unionwithkey_v : v :=
  Closure (merge_env MapProg_env_34 (merge_env MapProg_env_0 init_env)) (mlit "v15") (ast.Fun (mlit "v16") (ast.Fun (mlit "v17") (ast.Fun (mlit "v18") (ast.Mat (ast.Con none [ast.Var (Short (mlit "v16")), ast.Con none [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v18"))]]) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon none [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v11"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Tip"))) [], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "hedgeunionwithkey")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v14"))], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "None"))) []], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])])])]))))
/- HOL4: MapProg_env_35 = write «unionWithKey» unionwithkey_v MapProg_env_34 -/
def MapProg_env_35 : sem_env v :=
  write (mlit "unionWithKey") unionwithkey_v MapProg_env_34
/- HOL4: unionwith_v =
  Closure (merge_env MapProg_env_35 (merge_env MapProg_env_0 init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Fun «v7»
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «unionWithKey»); Var (Short «v4»)];
                       Fun «v3»
                         (Fun «v2»
                            (Fun «v1» (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])))];
                    Var (Short «v6»)]; Var (Short «v7»)])))) -/
def unionwith_v : v :=
  Closure (merge_env MapProg_env_35 (merge_env MapProg_env_0 init_env)) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "unionWithKey")), ast.Var (Short (mlit "v4"))], ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))]))))
/- HOL4: MapProg_env_36 = write «unionWith» unionwith_v MapProg_env_35 -/
def MapProg_env_36 : sem_env v :=
  write (mlit "unionWith") unionwith_v MapProg_env_35
/- HOL4: foldrwithkey_v =
  Recclosure (merge_env MapProg_env_36 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_36 (merge_env MapProg_env_0 init_env)) [((mlit "foldrWithKey"),(mlit "v6"), ast.Fun (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Var (Short (mlit "v8"))), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Var (Short (mlit "v6"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v1"))]]], ast.Var (Short (mlit "v2"))])])))] (mlit "foldrWithKey")
/- HOL4: MapProg_env_37 = write «foldrWithKey» foldrwithkey_v MapProg_env_36 -/
def MapProg_env_37 : sem_env v :=
  write (mlit "foldrWithKey") foldrwithkey_v MapProg_env_36
/- HOL4: toasclist_v =
  Closure (merge_env MapProg_env_37 (merge_env MapProg_env_0 init_env)) «v4»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «foldrWithKey»);
              Fun «v3»
                (Fun «v2»
                   (Fun «v1» (Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])))];
           Con (SOME (Short «[]»)) []]; Var (Short «v4»)]) -/
def toasclist_v : v :=
  Closure (merge_env MapProg_env_37 (merge_env MapProg_env_0 init_env)) (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v4"))])
/- HOL4: MapProg_env_38 = write «toAscList» toasclist_v MapProg_env_37 -/
def MapProg_env_38 : sem_env v :=
  write (mlit "toAscList") toasclist_v MapProg_env_37
/- HOL4: compare_1_v =
  Closure (merge_env MapProg_env_38 (merge_env MapProg_env_0 init_env)) «v1»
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
  Closure (merge_env MapProg_env_38 (merge_env MapProg_env_0 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "compare"))), ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Pair") (Short (mlit "compare"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "v3"))]], ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "v4"))]]))))
/- HOL4: MapProg_env_39 = write «compare» compare_1_v MapProg_env_38 -/
def MapProg_env_39 : sem_env v :=
  write (mlit "compare") compare_1_v MapProg_env_38
/- HOL4: mapwithkey_v =
  Recclosure (merge_env MapProg_env_39 (merge_env MapProg_env_0 init_env))
    [(«mapWithKey»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
            (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Bin»))
               [Var (Short «v5»); Var (Short «v4»);
                App Opapp [App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «mapWithKey»); Var (Short «v6»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «mapWithKey»); Var (Short «v6»)]; Var (Short «v1»)]])]))] «mapWithKey» -/
def mapwithkey_v : v :=
  Recclosure (merge_env MapProg_env_39 (merge_env MapProg_env_0 init_env)) [((mlit "mapWithKey"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Bin"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapWithKey")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapWithKey")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]])]))] (mlit "mapWithKey")
/- HOL4: MapProg_env_40 = write «mapWithKey» mapwithkey_v MapProg_env_39 -/
def MapProg_env_40 : sem_env v :=
  write (mlit "mapWithKey") mapwithkey_v MapProg_env_39
/- HOL4: map_1_v =
  Closure (merge_env MapProg_env_40 (merge_env MapProg_env_0 init_env)) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp [Var (Short «mapWithKey»); Fun «v2» (Fun «v1» (App Opapp [Var (Short «v3»); Var (Short «v1»)]))];
           Var (Short «v4»)])) -/
def map_1_v : v :=
  Closure (merge_env MapProg_env_40 (merge_env MapProg_env_0 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapWithKey")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4"))]))
/- HOL4: MapProg_env_41 = write «map» map_1_v MapProg_env_40 -/
def MapProg_env_41 : sem_env v :=
  write (mlit "map") map_1_v MapProg_env_40
/- HOL4: issubmapofby_v =
  Closure (merge_env MapProg_env_41 (merge_env MapProg_env_0 init_env)) «v1»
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
  Closure (merge_env MapProg_env_41 (merge_env MapProg_env_0 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "submap'")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))])))))
/- HOL4: MapProg_env_42 = write «isSubmapOfBy» issubmapofby_v MapProg_env_41 -/
def MapProg_env_42 : sem_env v :=
  write (mlit "isSubmapOfBy") issubmapofby_v MapProg_env_41
/- HOL4: issubmapof_v =
  Closure (merge_env MapProg_env_42 (merge_env MapProg_env_0 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [Var (Short «isSubmapOfBy»); Var (Short «v3»)];
                    Fun «v2» (Fun «v1» (App Equality [Var (Short «v2»); Var (Short «v1»)]))]; Var (Short «v4»)];
              Var (Short «v5»)]))) -/
def issubmapof_v : v :=
  Closure (merge_env MapProg_env_42 (merge_env MapProg_env_0 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubmapOfBy")), ast.Var (Short (mlit "v3"))], ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))])))
/- HOL4: MapProg_env_43 = write «isSubmapOf» issubmapof_v MapProg_env_42 -/
def MapProg_env_43 : sem_env v :=
  write (mlit "isSubmapOf") issubmapof_v MapProg_env_42
/- HOL4: fromlist_v =
  Closure (merge_env MapProg_env_43 (merge_env MapProg_env_0 init_env)) «v5»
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
  Closure (merge_env MapProg_env_43 (merge_env MapProg_env_0 init_env)) (mlit "v5") (ast.Fun (mlit "v6") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "foldr"))), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))])], ast.Var (Short (mlit "empty"))], ast.Var (Short (mlit "v6"))]))
/- HOL4: MapProg_env_44 = write «fromList» fromlist_v MapProg_env_43 -/
def MapProg_env_44 : sem_env v :=
  write (mlit "fromList") fromlist_v MapProg_env_43
/- HOL4: filterwithkey_v =
  Recclosure (merge_env MapProg_env_44 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_44 (merge_env MapProg_env_0 init_env)) [((mlit "filterWithKey"),(mlit "v8"), ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.Con (some (Short (mlit "Tip"))) []), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "link2")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))))]))] (mlit "filterWithKey")
/- HOL4: MapProg_env_45 = write «filterWithKey» filterwithkey_v MapProg_env_44 -/
def MapProg_env_45 : sem_env v :=
  write (mlit "filterWithKey") filterwithkey_v MapProg_env_44
/- HOL4: filter_1_v =
  Closure (merge_env MapProg_env_45 (merge_env MapProg_env_0 init_env)) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp [Var (Short «filterWithKey»); Fun «v2» (Fun «v1» (App Opapp [Var (Short «v3»); Var (Short «v1»)]))];
           Var (Short «v4»)])) -/
def filter_1_v : v :=
  Closure (merge_env MapProg_env_45 (merge_env MapProg_env_0 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4"))]))
/- HOL4: MapProg_env_46 = write «filter» filter_1_v MapProg_env_45 -/
def MapProg_env_46 : sem_env v :=
  write (mlit "filter") filter_1_v MapProg_env_45
/- HOL4: every_1_v =
  Recclosure (merge_env MapProg_env_46 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_46 (merge_env MapProg_env_0 init_env)) [((mlit "all"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]))]))] (mlit "all")
/- HOL4: MapProg_env_47 = write «all» every_1_v MapProg_env_46 -/
def MapProg_env_47 : sem_env v :=
  write (mlit "all") every_1_v MapProg_env_46
/- HOL4: exists_1_v =
  Recclosure (merge_env MapProg_env_47 (merge_env MapProg_env_0 init_env))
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
  Recclosure (merge_env MapProg_env_47 (merge_env MapProg_env_0 init_env)) [((mlit "exists"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Tip"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Bin"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]))))]))] (mlit "exists")
/- HOL4: MapProg_env_48 = write «exists» exists_1_v MapProg_env_47 -/
def MapProg_env_48 : sem_env v :=
  write (mlit "exists") exists_1_v MapProg_env_47
/- HOL4: diff_v =
  Closure (merge_env empty_env (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) «v9»
    (Fun «v8»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Map»)) [Pvar «v5»; Pvar «v4»],
                Con (SOME (Short «Map»))
                  [Var (Short «v7»);
                   App Opapp
                     [App Opapp
                        [Var (Short «filterWithKey»);
                         Fun «v3»
                           (Fun «v2»
                              (Mat
                                 (App Opapp
                                    [App Opapp [App Opapp [Var (Short «lookup»); Var (Short «v7»)]; Var (Short «v3»)];
                                     Var (Short «v4»)])
                                 [(Pcon (SOME (Short «None»)) [],
                                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]))]; Var (Short «v6»)]])])])) -/
def diff_v : v :=
  Closure (merge_env empty_env (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v9") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v7")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Mat (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]))], ast.Var (Short (mlit "v6"))]])])]))
/- HOL4: MapProg_env_49 = write «diff» diff_v empty_env -/
def MapProg_env_49 : sem_env v :=
  write (mlit "diff") diff_v empty_env
/- HOL4: lookup_1_v_0 =
  Closure (merge_env MapProg_env_49 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «lookup»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)])])) -/
def lookup_1_v_0 : v :=
  Closure (merge_env MapProg_env_49 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: MapProg_env_50 = write «lookup» lookup_1_v_0 MapProg_env_49 -/
def MapProg_env_50 : sem_env v :=
  write (mlit "lookup") lookup_1_v_0 MapProg_env_49
/- HOL4: member_1_v_0 =
  Closure (merge_env MapProg_env_50 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «member»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)])])) -/
def member_1_v_0 : v :=
  Closure (merge_env MapProg_env_50 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: MapProg_env_51 = write «member» member_1_v_0 MapProg_env_50 -/
def MapProg_env_51 : sem_env v :=
  write (mlit "member") member_1_v_0 MapProg_env_50
/- HOL4: insert_1_v =
  Closure (merge_env MapProg_env_51 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v5»
    (Fun «v3»
       (Fun «v4»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
               Con (SOME (Short «Map»))
                 [Var (Short «v2»);
                  App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v2»)]; Var (Short «v3»)];
                        Var (Short «v4»)]; Var (Short «v1»)]])]))) -/
def insert_1_v : v :=
  Closure (merge_env MapProg_env_51 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v5") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]])])))
/- HOL4: MapProg_env_52 = write «insert» insert_1_v MapProg_env_51 -/
def MapProg_env_52 : sem_env v :=
  write (mlit "insert") insert_1_v MapProg_env_51
/- HOL4: delete_1_v_0 =
  Closure (merge_env MapProg_env_52 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Map»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «delete»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)]])])) -/
def delete_1_v_0 : v :=
  Closure (merge_env MapProg_env_52 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v4") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: MapProg_env_53 = write «delete» delete_1_v_0 MapProg_env_52 -/
def MapProg_env_53 : sem_env v :=
  write (mlit "delete") delete_1_v_0 MapProg_env_52
/- HOL4: null_1_v_0 =
  Closure (merge_env MapProg_env_53 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «null»); Var (Short «v1»)])]) -/
def null_1_v_0 : v :=
  Closure (merge_env MapProg_env_53 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "null")), ast.Var (Short (mlit "v1"))])])
/- HOL4: MapProg_env_54 = write «null» null_1_v_0 MapProg_env_53 -/
def MapProg_env_54 : sem_env v :=
  write (mlit "null") null_1_v_0 MapProg_env_53
/- HOL4: size_1_v_0 =
  Closure (merge_env MapProg_env_54 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «size»); Var (Short «v1»)])]) -/
def size_1_v_0 : v :=
  Closure (merge_env MapProg_env_54 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v1"))])])
/- HOL4: MapProg_env_55 = write «size» size_1_v_0 MapProg_env_54 -/
def MapProg_env_55 : sem_env v :=
  write (mlit "size") size_1_v_0 MapProg_env_54
/- HOL4: empty_1_v =
  Closure (merge_env MapProg_env_55 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v1» (Con (SOME (Short «Map»)) [Var (Short «v1»); Var (Short «empty»)]) -/
def empty_1_v : v :=
  Closure (merge_env MapProg_env_55 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "empty"))])
/- HOL4: MapProg_env_56 = write «empty» empty_1_v MapProg_env_55 -/
def MapProg_env_56 : sem_env v :=
  write (mlit "empty") empty_1_v MapProg_env_55
/- HOL4: singleton_1_v =
  Closure (merge_env MapProg_env_56 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «Map»))
             [Var (Short «v1»); App Opapp [App Opapp [Var (Short «singleton»); Var (Short «v2»)]; Var (Short «v3»)]]))) -/
def singleton_1_v : v :=
  Closure (merge_env MapProg_env_56 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "singleton")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]])))
/- HOL4: MapProg_env_57 = write «singleton» singleton_1_v MapProg_env_56 -/
def MapProg_env_57 : sem_env v :=
  write (mlit "singleton") singleton_1_v MapProg_env_56
/- HOL4: union_1_v =
  Closure (merge_env MapProg_env_57 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Map»))
                  [Var (Short «v4»);
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «union»); Var (Short «v4»)]; Var (Short «v3»)]; Var (Short «v1»)]])])])) -/
def union_1_v : v :=
  Closure (merge_env MapProg_env_57 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "union")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])])]))
/- HOL4: MapProg_env_58 = write «union» union_1_v MapProg_env_57 -/
def MapProg_env_58 : sem_env v :=
  write (mlit "union") union_1_v MapProg_env_57
/- HOL4: unionwith_v_0 =
  Closure (merge_env MapProg_env_58 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v5»
    (Fun «v7»
       (Fun «v6»
          (Mat (Var (Short «v7»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «Map»))
                     [Var (Short «v4»);
                      App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «unionWith»); Var (Short «v4»)]; Var (Short «v5»)];
                            Var (Short «v3»)]; Var (Short «v1»)]])])]))) -/
def unionwith_v_0 : v :=
  Closure (merge_env MapProg_env_58 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "unionWith")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])])])))
/- HOL4: MapProg_env_59 = write «unionWith» unionwith_v_0 MapProg_env_58 -/
def MapProg_env_59 : sem_env v :=
  write (mlit "unionWith") unionwith_v_0 MapProg_env_58
/- HOL4: unionwithkey_v_0 =
  Closure (merge_env MapProg_env_59 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v5»
    (Fun «v7»
       (Fun «v6»
          (Mat (Var (Short «v7»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «Map»))
                     [Var (Short «v4»);
                      App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «unionWithKey»); Var (Short «v4»)]; Var (Short «v5»)];
                            Var (Short «v3»)]; Var (Short «v1»)]])])]))) -/
def unionwithkey_v_0 : v :=
  Closure (merge_env MapProg_env_59 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v4")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "unionWithKey")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])])])))
/- HOL4: MapProg_env_60 = write «unionWithKey» unionwithkey_v_0 MapProg_env_59 -/
def MapProg_env_60 : sem_env v :=
  write (mlit "unionWithKey") unionwithkey_v_0 MapProg_env_59
/- HOL4: foldrwithkey_v_0 =
  Closure (merge_env MapProg_env_60 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v5»
       (Fun «v4»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «foldrWithKey»); Var (Short «v3»)]; Var (Short «v5»)];
                  Var (Short «v1»)])]))) -/
def foldrwithkey_v_0 : v :=
  Closure (merge_env MapProg_env_60 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v5") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldrWithKey")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v1"))])])))
/- HOL4: MapProg_env_61 = write «foldrWithKey» foldrwithkey_v_0 MapProg_env_60 -/
def MapProg_env_61 : sem_env v :=
  write (mlit "foldrWithKey") foldrwithkey_v_0 MapProg_env_60
/- HOL4: map_1_v_0 =
  Closure (merge_env MapProg_env_61 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Map»))
              [Var (Short «v2»); App Opapp [App Opapp [Var (Short «map»); Var (Short «v3»)]; Var (Short «v1»)]])])) -/
def map_1_v_0 : v :=
  Closure (merge_env MapProg_env_61 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "map")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: MapProg_env_62 = write «map» map_1_v_0 MapProg_env_61 -/
def MapProg_env_62 : sem_env v :=
  write (mlit "map") map_1_v_0 MapProg_env_61
/- HOL4: mapwithkey_v_0 =
  Closure (merge_env MapProg_env_62 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Map»))
              [Var (Short «v2»); App Opapp [App Opapp [Var (Short «mapWithKey»); Var (Short «v3»)]; Var (Short «v1»)]])])) -/
def mapwithkey_v_0 : v :=
  Closure (merge_env MapProg_env_62 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapWithKey")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: MapProg_env_63 = write «mapWithKey» mapwithkey_v_0 MapProg_env_62 -/
def MapProg_env_63 : sem_env v :=
  write (mlit "mapWithKey") mapwithkey_v_0 MapProg_env_62
/- HOL4: toasclist_v_0 =
  Closure (merge_env MapProg_env_63 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «toAscList»); Var (Short «v1»)])]) -/
def toasclist_v_0 : v :=
  Closure (merge_env MapProg_env_63 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "v1"))])])
/- HOL4: MapProg_env_64 = write «toAscList» toasclist_v_0 MapProg_env_63 -/
def MapProg_env_64 : sem_env v :=
  write (mlit "toAscList") toasclist_v_0 MapProg_env_63
/- HOL4: fromlist_v_0 =
  Closure (merge_env MapProg_env_64 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v1»
    (Fun «v2»
       (Con (SOME (Short «Map»))
          [Var (Short «v1»); App Opapp [App Opapp [Var (Short «fromList»); Var (Short «v1»)]; Var (Short «v2»)]])) -/
def fromlist_v_0 : v :=
  Closure (merge_env MapProg_env_64 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromList")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]]))
/- HOL4: MapProg_env_65 = write «fromList» fromlist_v_0 MapProg_env_64 -/
def MapProg_env_65 : sem_env v :=
  write (mlit "fromList") fromlist_v_0 MapProg_env_64
/- HOL4: issubmapby_v =
  Closure (merge_env MapProg_env_65 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v5»
    (Fun «v7»
       (Fun «v6»
          (Mat (Var (Short «v7»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «isSubmapOfBy»); Var (Short «v4»)]; Var (Short «v5»)];
                         Var (Short «v3»)]; Var (Short «v1»)])])]))) -/
def issubmapby_v : v :=
  Closure (merge_env MapProg_env_65 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubmapOfBy")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])])])))
/- HOL4: MapProg_env_66 = write «isSubmapBy» issubmapby_v MapProg_env_65 -/
def MapProg_env_66 : sem_env v :=
  write (mlit "isSubmapBy") issubmapby_v MapProg_env_65
/- HOL4: issubmap_v =
  Closure (merge_env MapProg_env_66 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «isSubmapBy»); Fun «v2» (Fun «v1» (App Equality [Var (Short «v2»); Var (Short «v1»)]))];
              Var (Short «v3»)]; Var (Short «v4»)])) -/
def issubmap_v : v :=
  Closure (merge_env MapProg_env_66 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubmapBy")), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))]))
/- HOL4: MapProg_env_67 = write «isSubmap» issubmap_v MapProg_env_66 -/
def MapProg_env_67 : sem_env v :=
  write (mlit "isSubmap") issubmap_v MapProg_env_66
/- HOL4: all_1_v =
  Closure (merge_env MapProg_env_67 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Short «all»); Var (Short «v3»)]; Var (Short «v1»)])])) -/
def all_1_v : v :=
  Closure (merge_env MapProg_env_67 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: MapProg_env_68 = write «all» all_1_v MapProg_env_67 -/
def MapProg_env_68 : sem_env v :=
  write (mlit "all") all_1_v MapProg_env_67
/- HOL4: exists_1_v_0 =
  Closure (merge_env MapProg_env_68 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Short «exists»); Var (Short «v3»)]; Var (Short «v1»)])])) -/
def exists_1_v_0 : v :=
  Closure (merge_env MapProg_env_68 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: MapProg_env_69 = write «exists» exists_1_v_0 MapProg_env_68 -/
def MapProg_env_69 : sem_env v :=
  write (mlit "exists") exists_1_v_0 MapProg_env_68
/- HOL4: filterwithkey_v_0 =
  Closure (merge_env MapProg_env_69 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Map»))
              [Var (Short «v2»);
               App Opapp [App Opapp [Var (Short «filterWithKey»); Var (Short «v3»)]; Var (Short «v1»)]])])) -/
def filterwithkey_v_0 : v :=
  Closure (merge_env MapProg_env_69 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filterWithKey")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: MapProg_env_70 = write «filterWithKey» filterwithkey_v_0 MapProg_env_69 -/
def MapProg_env_70 : sem_env v :=
  write (mlit "filterWithKey") filterwithkey_v_0 MapProg_env_69
/- HOL4: filter_1_v_0 =
  Closure (merge_env MapProg_env_70 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Map»))
              [Var (Short «v2»); App Opapp [App Opapp [Var (Short «filter»); Var (Short «v3»)]; Var (Short «v1»)]])])) -/
def filter_1_v_0 : v :=
  Closure (merge_env MapProg_env_70 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Map"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: MapProg_env_71 = write «filter» filter_1_v_0 MapProg_env_70 -/
def MapProg_env_71 : sem_env v :=
  write (mlit "filter") filter_1_v_0 MapProg_env_70
/- HOL4: compare_1_v_0 =
  Closure (merge_env MapProg_env_71 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env))))
    «v7»
    (Fun «v6»
       (Fun «v5»
          (Mat (Var (Short «v6»))
             [(Pcon (SOME (Short «Map»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «Map»)) [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «compare»); Var (Short «v4»)]; Var (Short «v7»)];
                         Var (Short «v3»)]; Var (Short «v1»)])])]))) -/
def compare_1_v_0 : v :=
  Closure (merge_env MapProg_env_71 (merge_env empty_env (merge_env MapProg_env_48 (merge_env MapProg_env_0 init_env)))) (mlit "v7") (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Map"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "compare")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])])])))
/- HOL4: MapProg_env_72 = write «compare» compare_1_v_0 MapProg_env_71 -/
def MapProg_env_72 : sem_env v :=
  write (mlit "compare") compare_1_v_0 MapProg_env_71
/- HOL4: MapProg_env_73 = write_mod «Map» MapProg_env_72 empty_env -/
def MapProg_env_73 : sem_env v :=
  write_mod (mlit "Map") MapProg_env_72 empty_env
/- HOL4: MapProg_env_74 = merge_env MapProg_env_73 MapProg_env_0 -/
def MapProg_env_74 : sem_env v :=
  merge_env MapProg_env_73 MapProg_env_0
/- HOL4: ∀ffi po.
    MapProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := some_chars_vector_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def MapProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 10, next_exn_stamp := 5, ptr_eq_oracle := some_chars_vector_po x.2}
/- HOL4: ∀ffi po.
    MapProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 11; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := some_chars_vector_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def MapProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 11, next_exn_stamp := 5, ptr_eq_oracle := some_chars_vector_po x.2}
/- HOL4: ∀ffi po.
    MapProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 11; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ratio_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def MapProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 11, next_exn_stamp := 5, ptr_eq_oracle := ratio_po x.2}
/- HOL4: ∀ffi po.
    MapProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 11; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := delta_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def MapProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 11, next_exn_stamp := 5, ptr_eq_oracle := delta_po x.2}
/- HOL4: ∀ffi po.
    MapProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 11; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def MapProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 11, next_exn_stamp := 5, ptr_eq_oracle := empty_po x.2}

private structure TemporaryCode where
  temp_unionwithkey_code : ast.exp
  temp_unionwith_code : ast.exp
  temp_union_code : ast.exp
  temp_union_1_code : ast.exp
  temp_trim_code : ast.exp
  temp_toasclist_code : ast.exp
  temp_size_1_code : ast.exp
  temp_singleton_code : ast.exp
  temp_singleton_1_code : ast.exp
  temp_ratio_code : ast.exp
  temp_null_1_code : ast.exp
  temp_member_1_code : ast.exp
  temp_mapwithkey_code : ast.exp
  temp_map_1_code : ast.exp
  temp_lookup_1_code : ast.exp
  temp_issubmapofby_code : ast.exp
  temp_issubmapof_code : ast.exp
  temp_issubmapby_code : ast.exp
  temp_issubmap_code : ast.exp
  temp_insert_1_code : ast.exp
  temp_glue_code : ast.exp
  temp_fromlist_code : ast.exp
  temp_foldrwithkey_code : ast.exp
  temp_filterwithkey_code : ast.exp
  temp_filterlt_code : ast.exp
  temp_filtergt_code : ast.exp
  temp_filter_1_code : ast.exp
  temp_exists_1_code : ast.exp
  temp_empty_code : ast.exp
  temp_empty_1_code : ast.exp
  temp_diff_code : ast.exp
  temp_delta_code : ast.exp
  temp_delete_1_code : ast.exp
  temp_compare_1_code : ast.exp
  temp_bin_code : ast.exp
  temp_balancer_code : ast.exp
  temp_balancel_code : ast.exp
  temp_all_1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: MapProg$@temp____unionwithkey_code____ : exp -/
def temp_unionwithkey_code : ast.exp := temporaryCode.temp_unionwithkey_code
/- HOL4: MapProg$@temp____unionwith_code____ : exp -/
def temp_unionwith_code : ast.exp := temporaryCode.temp_unionwith_code
/- HOL4: MapProg$@temp____union_code____ : exp -/
def temp_union_code : ast.exp := temporaryCode.temp_union_code
/- HOL4: MapProg$@temp____union_1_code____ : exp -/
def temp_union_1_code : ast.exp := temporaryCode.temp_union_1_code
/- HOL4: MapProg$@temp____trim_code____ : exp -/
def temp_trim_code : ast.exp := temporaryCode.temp_trim_code
/- HOL4: MapProg$@temp____toasclist_code____ : exp -/
def temp_toasclist_code : ast.exp := temporaryCode.temp_toasclist_code
/- HOL4: MapProg$@temp____size_1_code____ : exp -/
def temp_size_1_code : ast.exp := temporaryCode.temp_size_1_code
/- HOL4: MapProg$@temp____singleton_code____ : exp -/
def temp_singleton_code : ast.exp := temporaryCode.temp_singleton_code
/- HOL4: MapProg$@temp____singleton_1_code____ : exp -/
def temp_singleton_1_code : ast.exp := temporaryCode.temp_singleton_1_code
/- HOL4: MapProg$@temp____ratio_code____ : exp -/
def temp_ratio_code : ast.exp := temporaryCode.temp_ratio_code
/- HOL4: MapProg$@temp____null_1_code____ : exp -/
def temp_null_1_code : ast.exp := temporaryCode.temp_null_1_code
/- HOL4: MapProg$@temp____member_1_code____ : exp -/
def temp_member_1_code : ast.exp := temporaryCode.temp_member_1_code
/- HOL4: MapProg$@temp____mapwithkey_code____ : exp -/
def temp_mapwithkey_code : ast.exp := temporaryCode.temp_mapwithkey_code
/- HOL4: MapProg$@temp____map_1_code____ : exp -/
def temp_map_1_code : ast.exp := temporaryCode.temp_map_1_code
/- HOL4: MapProg$@temp____lookup_1_code____ : exp -/
def temp_lookup_1_code : ast.exp := temporaryCode.temp_lookup_1_code
/- HOL4: MapProg$@temp____issubmapofby_code____ : exp -/
def temp_issubmapofby_code : ast.exp := temporaryCode.temp_issubmapofby_code
/- HOL4: MapProg$@temp____issubmapof_code____ : exp -/
def temp_issubmapof_code : ast.exp := temporaryCode.temp_issubmapof_code
/- HOL4: MapProg$@temp____issubmapby_code____ : exp -/
def temp_issubmapby_code : ast.exp := temporaryCode.temp_issubmapby_code
/- HOL4: MapProg$@temp____issubmap_code____ : exp -/
def temp_issubmap_code : ast.exp := temporaryCode.temp_issubmap_code
/- HOL4: MapProg$@temp____insert_1_code____ : exp -/
def temp_insert_1_code : ast.exp := temporaryCode.temp_insert_1_code
/- HOL4: MapProg$@temp____glue_code____ : exp -/
def temp_glue_code : ast.exp := temporaryCode.temp_glue_code
/- HOL4: MapProg$@temp____fromlist_code____ : exp -/
def temp_fromlist_code : ast.exp := temporaryCode.temp_fromlist_code
/- HOL4: MapProg$@temp____foldrwithkey_code____ : exp -/
def temp_foldrwithkey_code : ast.exp := temporaryCode.temp_foldrwithkey_code
/- HOL4: MapProg$@temp____filterwithkey_code____ : exp -/
def temp_filterwithkey_code : ast.exp := temporaryCode.temp_filterwithkey_code
/- HOL4: MapProg$@temp____filterlt_code____ : exp -/
def temp_filterlt_code : ast.exp := temporaryCode.temp_filterlt_code
/- HOL4: MapProg$@temp____filtergt_code____ : exp -/
def temp_filtergt_code : ast.exp := temporaryCode.temp_filtergt_code
/- HOL4: MapProg$@temp____filter_1_code____ : exp -/
def temp_filter_1_code : ast.exp := temporaryCode.temp_filter_1_code
/- HOL4: MapProg$@temp____exists_1_code____ : exp -/
def temp_exists_1_code : ast.exp := temporaryCode.temp_exists_1_code
/- HOL4: MapProg$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: MapProg$@temp____empty_1_code____ : exp -/
def temp_empty_1_code : ast.exp := temporaryCode.temp_empty_1_code
/- HOL4: MapProg$@temp____diff_code____ : exp -/
def temp_diff_code : ast.exp := temporaryCode.temp_diff_code
/- HOL4: MapProg$@temp____delta_code____ : exp -/
def temp_delta_code : ast.exp := temporaryCode.temp_delta_code
/- HOL4: MapProg$@temp____delete_1_code____ : exp -/
def temp_delete_1_code : ast.exp := temporaryCode.temp_delete_1_code
/- HOL4: MapProg$@temp____compare_1_code____ : exp -/
def temp_compare_1_code : ast.exp := temporaryCode.temp_compare_1_code
/- HOL4: MapProg$@temp____bin_code____ : exp -/
def temp_bin_code : ast.exp := temporaryCode.temp_bin_code
/- HOL4: MapProg$@temp____balancer_code____ : exp -/
def temp_balancer_code : ast.exp := temporaryCode.temp_balancer_code
/- HOL4: MapProg$@temp____balancel_code____ : exp -/
def temp_balancel_code : ast.exp := temporaryCode.temp_balancel_code
/- HOL4: MapProg$@temp____all_1_code____ : exp -/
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
  unfold deletefindmax_side deletefindmin_side
  split <;> assumption

/- HOL4: MAP_TYPE a b (mlmap$empty cmp) v ∧ TotOrd cmp ⇒
  FMAP_TYPE cmp a b FEMPTY v -/
theorem MAP_TYPE_empty_IMP_FMAP_TYPE (a : α → v → Prop) (b : β → v → Prop)
    (cmp : balanced_map.C α) (w : v) :
    MAP_TYPE a b (mlmap.empty cmp) w ∧ TotOrd cmp → FMAP_TYPE cmp a b FEMPTY w := by
  rintro ⟨hm, ho⟩
  exact ⟨mlmap.empty cmp, (mlmap.empty_thm (β := β) (γ := β) cmp).1.mpr ho, rfl, hm, rfl⟩

/- HOL4: (MAP_TYPE b a --> b --> OPTION_TYPE a) mlmap$lookup v ⇒
  (FMAP_TYPE cmp b a --> b --> OPTION_TYPE a) FLOOKUP v -/
theorem IMP_FMAP_TYPE_FLOOKUP (b : α → v → Prop) (a : β → v → Prop)
    (cmp : balanced_map.C α) (w : v) :
    Arrow (MAP_TYPE b a) (Arrow b (OPTION_TYPE a)) mlmap.lookup w →
    Arrow (FMAP_TYPE cmp b a) (Arrow b (OPTION_TYPE a)) FLOOKUP w := by
  rintro h _ mv ⟨m,hok,rfl,hm,hc⟩ rs po
  obtain ⟨e,t,l,q,y,h1,h2,h3⟩ := h m mv hm rs po
  refine ⟨e,t,l,q,y,h1,h2,?_⟩
  rintro k kv hk rs' po'
  obtain ⟨e',t',l',q',z,h4,h5,h6⟩ := h3 k kv hk rs' po'
  refine ⟨e',t',l',q',z,h4,h5,?_⟩
  rw [← mlmap.lookup_thm m k hok]
  exact h6

/- HOL4: (MAP_TYPE b a --> (b:'a -> v -> bool) --> a --> MAP_TYPE b a) mlmap$insert v ⇒
  (FMAP_TYPE cmp b a --> b --> a --> FMAP_TYPE cmp b a) fmap_update v -/
theorem IMP_FMAP_TYPE_FUPDATE (b : α → v → Prop) (a : β → v → Prop)
    (cmp : balanced_map.C α) (w : v) :
    Arrow (MAP_TYPE b a) (Arrow b (Arrow a (MAP_TYPE b a))) mlmap.insert w →
    Arrow (FMAP_TYPE cmp b a) (Arrow b (Arrow a (FMAP_TYPE cmp b a))) misc.fmap_update w := by
  rintro h _ mv ⟨m,hok,rfl,hm,hc⟩ rs po
  obtain ⟨e,t,l,q,y,h1,h2,h3⟩ := h m mv hm rs po
  refine ⟨e,t,l,q,y,h1,h2,?_⟩
  rintro k kv hk rs' po'
  obtain ⟨e',t',l',q',z,h4,h5,h6⟩ := h3 k kv hk rs' po'
  refine ⟨e',t',l',q',z,h4,h5,?_⟩
  intro val vv hv rs'' po''
  obtain ⟨e'',t'',l'',q'',z',h7,h8,h9⟩ := h6 val vv hv rs'' po''
  refine ⟨e'',t'',l'',q'',z',h7,h8,?_⟩
  obtain ⟨ho,he⟩ := mlmap.insert_thm m k val hok
  exact ⟨_,ho,he,h9,hc⟩

/- HOL4: (MAP_TYPE b a --> (b:'a -> v -> bool) --> MAP_TYPE b a) mlmap$delete v ⇒
  (FMAP_TYPE cmp b a --> b --> FMAP_TYPE cmp b a) $\\ v -/
theorem IMP_FMAP_TYPE_DOMSUB [Nonempty α] [Nonempty β] (b : α → v → Prop) (a : β → v → Prop)
    (cmp : balanced_map.C α) (w : v) :
    Arrow (MAP_TYPE b a) (Arrow b (MAP_TYPE b a)) mlmap.delete w →
    Arrow (FMAP_TYPE cmp b a) (Arrow b (FMAP_TYPE cmp b a)) fdomsub w := by
  rintro h _ mv ⟨m,hok,rfl,hm,hc⟩ rs po
  obtain ⟨e,t,l,q,y,h1,h2,h3⟩ := h m mv hm rs po
  refine ⟨e,t,l,q,y,h1,h2,?_⟩
  rintro k kv hk rs' po'
  obtain ⟨e',t',l',q',z,h4,h5,h6⟩ := h3 k kv hk rs' po'
  refine ⟨e',t',l',q',z,h4,h5,?_⟩
  obtain ⟨ho,he⟩ := mlmap.delete_thm m k hok
  exact ⟨_,ho,he,h6,hc⟩

/- HOL4: (MAP_TYPE b a --> MAP_TYPE b a --> MAP_TYPE b a) mlmap$union v ⇒
  (FMAP_TYPE cmp b a --> FMAP_TYPE cmp b a --> FMAP_TYPE cmp b a) FUNION v -/
theorem IMP_FMAP_TYPE_FUNION (b : α → v → Prop) (a : β → v → Prop)
    (cmp : balanced_map.C α) (w : v) :
    Arrow (MAP_TYPE b a) (Arrow (MAP_TYPE b a) (MAP_TYPE b a)) mlmap.union w →
    Arrow (FMAP_TYPE cmp b a) (Arrow (FMAP_TYPE cmp b a) (FMAP_TYPE cmp b a)) FUNION w := by
  rintro h _ mv ⟨m,hok,rfl,hm,hc⟩ rs po
  obtain ⟨e,t,l,q,y,h1,h2,h3⟩ := h m mv hm rs po
  refine ⟨e,t,l,q,y,h1,h2,?_⟩
  rintro _ kv ⟨k,hko,rfl,hk,hkc⟩ rs' po'
  obtain ⟨e',t',l',q',z,h4,h5,h6⟩ := h3 k kv hk rs' po'
  refine ⟨e',t',l',q',z,h4,h5,?_⟩
  obtain ⟨ho,hcmp,he⟩ := mlmap.union_thm m k ⟨hok,hko,hc.trans hkc.symm⟩
  exact ⟨_,ho,he,h6,hcmp.trans hc⟩

/- HOL4: (MAP_TYPE b a --> MAP_TYPE b c --> MAP_TYPE b a) mlmap$diff v ⇒
  (FMAP_TYPE cmp b a --> FMAP_TYPE cmp b c --> FMAP_TYPE cmp b a) mlmap$fdiff_fdom v -/
theorem IMP_FMAP_TYPE_fdiff_fdom [Nonempty α] [Nonempty β] (b : α → v → Prop) (a : β → v → Prop)
    (c : γ → v → Prop) (cmp : balanced_map.C α) (w : v) :
    Arrow (MAP_TYPE b a) (Arrow (MAP_TYPE b c) (MAP_TYPE b a)) mlmap.diff w →
    Arrow (FMAP_TYPE cmp b a) (Arrow (FMAP_TYPE cmp b c) (FMAP_TYPE cmp b a)) mlmap.fdiff_fdom w := by
  rintro h _ mv ⟨m,hok,rfl,hm,hc⟩ rs po
  obtain ⟨e,t,l,q,y,h1,h2,h3⟩ := h m mv hm rs po
  refine ⟨e,t,l,q,y,h1,h2,?_⟩
  rintro _ kv ⟨k,hko,rfl,hk,hkc⟩ rs' po'
  obtain ⟨e',t',l',q',z,h4,h5,h6⟩ := h3 k kv hk rs' po'
  refine ⟨e',t',l',q',z,h4,h5,?_⟩
  obtain ⟨ho,he⟩ := mlmap.diff_thm m k ⟨hok,hko,hc.trans hkc.symm⟩
  exact ⟨_,ho,he,h6,hc⟩

/- HOL4: MAP_TYPE (key:'k -> v -> bool) (a:'a -> v -> bool) (mlmap$empty cmp) v ∧ TotOrd cmp ⇒
  FMAP_TYPE cmp key a FEMPTY v ∧
  ((MAP_TYPE key a --> key --> OPTION_TYPE a) mlmap$lookup v1 ⇒
   (FMAP_TYPE cmp key a --> key --> OPTION_TYPE a) FLOOKUP v1) ∧
  ((MAP_TYPE key a --> key --> a --> MAP_TYPE key a) mlmap$insert v1 ⇒
   (FMAP_TYPE cmp key a --> key --> a --> FMAP_TYPE cmp key a) fmap_update v1) ∧
  ((MAP_TYPE key a --> key --> MAP_TYPE key a) mlmap$delete v1 ⇒
   (FMAP_TYPE cmp key a --> key --> FMAP_TYPE cmp key a) $\\ v1) ∧
  ((MAP_TYPE key a --> MAP_TYPE key a --> MAP_TYPE key a) mlmap$union v1 ⇒
   (FMAP_TYPE cmp key a --> FMAP_TYPE cmp key a --> FMAP_TYPE cmp key a) FUNION v1) ∧
  ((MAP_TYPE key a --> MAP_TYPE key c --> MAP_TYPE key a) mlmap$diff v1 ⇒
   (FMAP_TYPE cmp key a --> FMAP_TYPE cmp key c --> FMAP_TYPE cmp key a) mlmap$fdiff_fdom v1) -/
theorem IMP_FMAP_TYPE_ops [Nonempty α] [Nonempty β]
    (key : α → v → Prop) (a : β → v → Prop) (c : γ → v → Prop)
    (cmp : balanced_map.C α) (w w1 : v) :
    MAP_TYPE key a (mlmap.empty cmp) w ∧ TotOrd cmp →
    FMAP_TYPE cmp key a FEMPTY w ∧
    (Arrow (MAP_TYPE key a) (Arrow key (OPTION_TYPE a)) mlmap.lookup w1 →
      Arrow (FMAP_TYPE cmp key a) (Arrow key (OPTION_TYPE a)) FLOOKUP w1) ∧
    (Arrow (MAP_TYPE key a) (Arrow key (Arrow a (MAP_TYPE key a))) mlmap.insert w1 →
      Arrow (FMAP_TYPE cmp key a) (Arrow key (Arrow a (FMAP_TYPE cmp key a))) misc.fmap_update w1) ∧
    (Arrow (MAP_TYPE key a) (Arrow key (MAP_TYPE key a)) mlmap.delete w1 →
      Arrow (FMAP_TYPE cmp key a) (Arrow key (FMAP_TYPE cmp key a)) fdomsub w1) ∧
    (Arrow (MAP_TYPE key a) (Arrow (MAP_TYPE key a) (MAP_TYPE key a)) mlmap.union w1 →
      Arrow (FMAP_TYPE cmp key a) (Arrow (FMAP_TYPE cmp key a) (FMAP_TYPE cmp key a)) FUNION w1) ∧
    (Arrow (MAP_TYPE key a) (Arrow (MAP_TYPE key c) (MAP_TYPE key a)) mlmap.diff w1 →
      Arrow (FMAP_TYPE cmp key a) (Arrow (FMAP_TYPE cmp key c) (FMAP_TYPE cmp key a)) mlmap.fdiff_fdom w1) := by
  intro h
  exact ⟨MAP_TYPE_empty_IMP_FMAP_TYPE _ _ _ _ h, IMP_FMAP_TYPE_FLOOKUP _ _ _ _,
    IMP_FMAP_TYPE_FUPDATE _ _ _ _, IMP_FMAP_TYPE_DOMSUB _ _ _ _,
    IMP_FMAP_TYPE_FUNION _ _ _ _, IMP_FMAP_TYPE_fdiff_fdom _ _ _ _ _⟩

end MapProg

open HOL Classical mlstring ast «namespace» semanticPrimitives ml_prog MapProg balanced_map std_prelude
open ml_translator hiding Eq And
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

-- Evaluation rules for the constructors used by the generated map code.

def mArrow (P Q : v → Prop) := Arrow (fun _ : Unit => P) (fun _ => Q) (_root_.id : Unit → Unit)

theorem mApp {e : sem_env v} {x y : exp} {P Q : v → Prop}
    (hx : Eval e x (mArrow P Q)) (hy : Eval e y P) : Eval e (App Opapp [x,y]) Q :=
  Eval_Arrow (fun _ : Unit => P) (fun _ => Q) _root_.id _ _ _ () hx hy

theorem mLet {e : sem_env v} {x y : exp} {P Q : v → Prop} {n : mlstring}
    (hx : Eval e x P) (hy : ∀ u, P u → Eval (write n u e) y Q) :
    Eval e (ast.Let (some n) x y) Q :=
  Eval_Let (fun _ : Unit => P) (fun _ => Q) _root_.id _ _ _ _ () ⟨hx,hy⟩

theorem mRec {e : sem_env v} {name arg : mlstring} {b : exp} {P Q : v → Prop}
    (h : ∀ u, P u → Eval (write arg u (write name (Recclosure e [(name,arg,b)] name) e)) b Q) :
    mArrow P Q (Recclosure e [(name,arg,b)] name) := by
  intro _ u hu rs po
  obtain ⟨z,m,p,he,hz⟩ := h u hu rs po
  refine ⟨_,_,m,p,z,?_,he,hz⟩
  simp [do_opapp,MAP,ALL_DISTINCT,find_recfun,build_rec_env,FOLDR,write]

theorem mLam {e : sem_env v} {n : mlstring} {x : exp} {P Q : v → Prop}
    (h : ∀ u, P u → Eval (write n u e) x Q) : Eval e (Fun n x) (mArrow P Q) :=
  Eval_Fun (fun _ : Unit => P) (fun _ => Q) _root_.id _ _ _ (fun u _ => h u)

theorem mCast {e : sem_env v} {x : exp} {P : α → v → Prop} {a b : α}
    (h : Eval e x (P a)) (eq : b = a) : Eval e x (P b) := eq.symm ▸ h

theorem mVar {e : sem_env v} {n : mlstring} {x : v} {P : v → Prop}
    (h : P x) (hn : nsLookup e.v (Short n) = some x) : Eval e (Var (Short n)) P :=
  Eval_Var_Short _ _ h _ _ hn

theorem mBound (ns : List mlstring) (h : (ns.map nameChars).Nodup) : ALL_DISTINCT ns := by
  induction ns with
  | nil => trivial
  | cons n ns ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact ⟨fun hn => h.1 (List.mem_map_of_mem hn),ih h.2⟩

theorem buildTip {e : sem_env v} (hTip : nsLookup e.c (Short (mlit "Tip")) = some (0,(TypeStamp (mlit "Tip") 9 0)))
     :
    Eval e (Con (some (Short (mlit "Tip"))) []) (fun z => z = Conv (some (TypeStamp (mlit "Tip") 9 0)) []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Tip") 9 0)
  refine ⟨hTip,trivial,?_⟩
  intro xs hs
  cases xs <;> simp [LIST_REL] at hs
  rfl

theorem matchTip {e : sem_env v} {x bTip bBin : exp} {Q : v → Prop}
    {n1 n2 n3 n4 n5 : mlstring}
    (hx : Eval e x (fun z => z = Conv (some (TypeStamp (mlit "Tip") 9 0)) []))
    (hTip : nsLookup e.c (Short (mlit "Tip")) = some (0,(TypeStamp (mlit "Tip") 9 0)))
    (hBin : nsLookup e.c (Short (mlit "Bin")) = some (5,(TypeStamp (mlit "Bin") 9 1)))
    (h : Eval {e with v := nsAppend (alist_to_ns []) e.v} bTip Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Tip"))) [],bTip),(Pcon (some (Short (mlit "Bin"))) [Pvar n1,Pvar n2,Pvar n3,Pvar n4,Pvar n5],bBin)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ rfl s
  refine ⟨?_,_,_,h ,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hTip,hBin]

theorem buildBin {e : sem_env v} {P1 P2 P3 P4 P5 : v → Prop} {x1 x2 x3 x4 x5 : exp}
    (hBin : nsLookup e.c (Short (mlit "Bin")) = some (5,(TypeStamp (mlit "Bin") 9 1)))
    (h1 : Eval e x1 P1) (h2 : Eval e x2 P2) (h3 : Eval e x3 P3) (h4 : Eval e x4 P4) (h5 : Eval e x5 P5) :
    Eval e (Con (some (Short (mlit "Bin"))) [x1,x2,x3,x4,x5]) (fun z => ∃ u1 u2 u3 u4 u5, z = Conv (some (TypeStamp (mlit "Bin") 9 1)) [u1,u2,u3,u4,u5] ∧ P1 u1 ∧ P2 u2 ∧ P3 u3 ∧ P4 u4 ∧ P5 u5) := by
  apply Eval_Con _ _ _ [(P1,x1),(P2,x2),(P3,x3),(P4,x4),(P5,x5)] (TypeStamp (mlit "Bin") 9 1)
  refine ⟨hBin,⟨h1,h2,h3,h4,h5,trivial⟩,?_⟩
  intro xs hs
  obtain _ | ⟨u1,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u2,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u3,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u4,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u5,xs⟩ := xs
  · simp [LIST_REL] at hs
  cases xs <;> simp [LIST_REL] at hs
  exact ⟨u1,u2,u3,u4,u5,rfl,hs⟩

theorem matchBin {e : sem_env v} {x bTip bBin : exp} {Q : v → Prop}
    {P1 P2 P3 P4 P5 : v → Prop} {n1 n2 n3 n4 n5 : mlstring}
    (hx : Eval e x (fun z => ∃ u1 u2 u3 u4 u5, z = Conv (some (TypeStamp (mlit "Bin") 9 1)) [u1,u2,u3,u4,u5] ∧ P1 u1 ∧ P2 u2 ∧ P3 u3 ∧ P4 u4 ∧ P5 u5))
    (hTip : nsLookup e.c (Short (mlit "Tip")) = some (0,(TypeStamp (mlit "Tip") 9 0)))
    (hBin : nsLookup e.c (Short (mlit "Bin")) = some (5,(TypeStamp (mlit "Bin") 9 1)))
    (hd : ALL_DISTINCT (pat_bindings (Pcon (some (Short (mlit "Bin"))) [Pvar n1,Pvar n2,Pvar n3,Pvar n4,Pvar n5])))
    (h : ∀ u1 u2 u3 u4 u5, P1 u1 → P2 u2 → P3 u3 → P4 u4 → P5 u5 →
      Eval {e with v := nsAppend (alist_to_ns [(n5,u5),(n4,u4),(n3,u3),(n2,u2),(n1,u1)]) e.v} bBin Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Tip"))) [],bTip),(Pcon (some (Short (mlit "Bin"))) [Pvar n1,Pvar n2,Pvar n3,Pvar n4,Pvar n5],bBin)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ ⟨u1,u2,u3,u4,u5,rfl,h1,h2,h3,h4,h5⟩ s
  refine ⟨?_,_,_,h u1 u2 u3 u4 u5 h1 h2 h3 h4 h5,?_⟩
  all_goals
    simp [pat_bindings,pats_bindings,ALL_DISTINCT] at hd
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hTip,hBin] <;> grind

theorem buildNone {e : sem_env v} (hNone : nsLookup e.c (Short (mlit "None")) = some (0,(TypeStamp (mlit "None") 2 0)))
     :
    Eval e (Con (some (Short (mlit "None"))) []) (fun z => z = Conv (some (TypeStamp (mlit "None") 2 0)) []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "None") 2 0)
  refine ⟨hNone,trivial,?_⟩
  intro xs hs
  cases xs <;> simp [LIST_REL] at hs
  rfl

theorem matchNone {e : sem_env v} {x bNone bSome : exp} {Q : v → Prop}
    {n1 : mlstring}
    (hx : Eval e x (fun z => z = Conv (some (TypeStamp (mlit "None") 2 0)) []))
    (hNone : nsLookup e.c (Short (mlit "None")) = some (0,(TypeStamp (mlit "None") 2 0)))
    (hSome : nsLookup e.c (Short (mlit "Some")) = some (1,(TypeStamp (mlit "Some") 2 1)))
    (h : Eval {e with v := nsAppend (alist_to_ns []) e.v} bNone Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "None"))) [],bNone),(Pcon (some (Short (mlit "Some"))) [Pvar n1],bSome)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ rfl s
  refine ⟨?_,_,_,h ,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hNone,hSome]

theorem buildSome {e : sem_env v} {P1 : v → Prop} {x1 : exp}
    (hSome : nsLookup e.c (Short (mlit "Some")) = some (1,(TypeStamp (mlit "Some") 2 1)))
    (h1 : Eval e x1 P1) :
    Eval e (Con (some (Short (mlit "Some"))) [x1]) (fun z => ∃ u1, z = Conv (some (TypeStamp (mlit "Some") 2 1)) [u1] ∧ P1 u1) := by
  apply Eval_Con _ _ _ [(P1,x1)] (TypeStamp (mlit "Some") 2 1)
  refine ⟨hSome,⟨h1,trivial⟩,?_⟩
  intro xs hs
  obtain _ | ⟨u1,xs⟩ := xs
  · simp [LIST_REL] at hs
  cases xs <;> simp [LIST_REL] at hs
  exact ⟨u1,rfl,hs⟩

theorem matchSome {e : sem_env v} {x bNone bSome : exp} {Q : v → Prop}
    {P1 : v → Prop} {n1 : mlstring}
    (hx : Eval e x (fun z => ∃ u1, z = Conv (some (TypeStamp (mlit "Some") 2 1)) [u1] ∧ P1 u1))
    (hNone : nsLookup e.c (Short (mlit "None")) = some (0,(TypeStamp (mlit "None") 2 0)))
    (hSome : nsLookup e.c (Short (mlit "Some")) = some (1,(TypeStamp (mlit "Some") 2 1)))
    (h : ∀ u1, P1 u1 →
      Eval {e with v := nsAppend (alist_to_ns [(n1,u1)]) e.v} bSome Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "None"))) [],bNone),(Pcon (some (Short (mlit "Some"))) [Pvar n1],bSome)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ ⟨u1,rfl,h1⟩ s
  refine ⟨?_,_,_,h u1 h1,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hNone,hSome]

theorem buildLess {e : sem_env v} (hLess : nsLookup e.c (Short (mlit "Less")) = some (0,(TypeStamp (mlit "Less") 3 0)))
     :
    Eval e (Con (some (Short (mlit "Less"))) []) (fun z => z = Conv (some (TypeStamp (mlit "Less") 3 0)) []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Less") 3 0)
  refine ⟨hLess,trivial,?_⟩
  intro xs hs
  cases xs <;> simp [LIST_REL] at hs
  rfl

theorem matchLess {e : sem_env v} {x bLess bEqual bGreater : exp} {Q : v → Prop}

    (hx : Eval e x (fun z => z = Conv (some (TypeStamp (mlit "Less") 3 0)) []))
    (hLess : nsLookup e.c (Short (mlit "Less")) = some (0,(TypeStamp (mlit "Less") 3 0)))
    (hEqual : nsLookup e.c (Short (mlit "Equal")) = some (0,(TypeStamp (mlit "Equal") 3 1)))
    (hGreater : nsLookup e.c (Short (mlit "Greater")) = some (0,(TypeStamp (mlit "Greater") 3 2)))
    (h : Eval {e with v := nsAppend (alist_to_ns []) e.v} bLess Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Less"))) [],bLess),(Pcon (some (Short (mlit "Equal"))) [],bEqual),(Pcon (some (Short (mlit "Greater"))) [],bGreater)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ rfl s
  refine ⟨?_,_,_,h ,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hLess,hEqual,hGreater]

theorem buildEqual {e : sem_env v} (hEqual : nsLookup e.c (Short (mlit "Equal")) = some (0,(TypeStamp (mlit "Equal") 3 1)))
     :
    Eval e (Con (some (Short (mlit "Equal"))) []) (fun z => z = Conv (some (TypeStamp (mlit "Equal") 3 1)) []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Equal") 3 1)
  refine ⟨hEqual,trivial,?_⟩
  intro xs hs
  cases xs <;> simp [LIST_REL] at hs
  rfl

theorem matchEqual {e : sem_env v} {x bLess bEqual bGreater : exp} {Q : v → Prop}

    (hx : Eval e x (fun z => z = Conv (some (TypeStamp (mlit "Equal") 3 1)) []))
    (hLess : nsLookup e.c (Short (mlit "Less")) = some (0,(TypeStamp (mlit "Less") 3 0)))
    (hEqual : nsLookup e.c (Short (mlit "Equal")) = some (0,(TypeStamp (mlit "Equal") 3 1)))
    (hGreater : nsLookup e.c (Short (mlit "Greater")) = some (0,(TypeStamp (mlit "Greater") 3 2)))
    (h : Eval {e with v := nsAppend (alist_to_ns []) e.v} bEqual Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Less"))) [],bLess),(Pcon (some (Short (mlit "Equal"))) [],bEqual),(Pcon (some (Short (mlit "Greater"))) [],bGreater)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ rfl s
  refine ⟨?_,_,_,h ,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hLess,hEqual,hGreater]

theorem buildGreater {e : sem_env v} (hGreater : nsLookup e.c (Short (mlit "Greater")) = some (0,(TypeStamp (mlit "Greater") 3 2)))
     :
    Eval e (Con (some (Short (mlit "Greater"))) []) (fun z => z = Conv (some (TypeStamp (mlit "Greater") 3 2)) []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Greater") 3 2)
  refine ⟨hGreater,trivial,?_⟩
  intro xs hs
  cases xs <;> simp [LIST_REL] at hs
  rfl

theorem matchGreater {e : sem_env v} {x bLess bEqual bGreater : exp} {Q : v → Prop}

    (hx : Eval e x (fun z => z = Conv (some (TypeStamp (mlit "Greater") 3 2)) []))
    (hLess : nsLookup e.c (Short (mlit "Less")) = some (0,(TypeStamp (mlit "Less") 3 0)))
    (hEqual : nsLookup e.c (Short (mlit "Equal")) = some (0,(TypeStamp (mlit "Equal") 3 1)))
    (hGreater : nsLookup e.c (Short (mlit "Greater")) = some (0,(TypeStamp (mlit "Greater") 3 2)))
    (h : Eval {e with v := nsAppend (alist_to_ns []) e.v} bGreater Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Less"))) [],bLess),(Pcon (some (Short (mlit "Equal"))) [],bEqual),(Pcon (some (Short (mlit "Greater"))) [],bGreater)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ rfl s
  refine ⟨?_,_,_,h ,?_⟩
  all_goals
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hLess,hEqual,hGreater]

theorem buildMap {e : sem_env v} {P1 P2 : v → Prop} {x1 x2 : exp}
    (hMap : nsLookup e.c (Short (mlit "Map")) = some (2,(TypeStamp (mlit "Map") 10 0)))
    (h1 : Eval e x1 P1) (h2 : Eval e x2 P2) :
    Eval e (Con (some (Short (mlit "Map"))) [x1,x2]) (fun z => ∃ u1 u2, z = Conv (some (TypeStamp (mlit "Map") 10 0)) [u1,u2] ∧ P1 u1 ∧ P2 u2) := by
  apply Eval_Con _ _ _ [(P1,x1),(P2,x2)] (TypeStamp (mlit "Map") 10 0)
  refine ⟨hMap,⟨h1,h2,trivial⟩,?_⟩
  intro xs hs
  obtain _ | ⟨u1,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u2,xs⟩ := xs
  · simp [LIST_REL] at hs
  cases xs <;> simp [LIST_REL] at hs
  exact ⟨u1,u2,rfl,hs⟩

theorem matchMap {e : sem_env v} {x bMap : exp} {Q : v → Prop}
    {P1 P2 : v → Prop} {n1 n2 : mlstring}
    (hx : Eval e x (fun z => ∃ u1 u2, z = Conv (some (TypeStamp (mlit "Map") 10 0)) [u1,u2] ∧ P1 u1 ∧ P2 u2))
    (hMap : nsLookup e.c (Short (mlit "Map")) = some (2,(TypeStamp (mlit "Map") 10 0)))
    (hd : ALL_DISTINCT (pat_bindings (Pcon (some (Short (mlit "Map"))) [Pvar n1,Pvar n2])))
    (h : ∀ u1 u2, P1 u1 → P2 u2 →
      Eval {e with v := nsAppend (alist_to_ns [(n2,u2),(n1,u1)]) e.v} bMap Q) :
    Eval e (Mat x [(Pcon (some (Short (mlit "Map"))) [Pvar n1,Pvar n2],bMap)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ ⟨u1,u2,rfl,h1,h2⟩ s
  refine ⟨?_,_,_,h u1 u2 h1 h2,?_⟩
  all_goals
    simp [pat_bindings,pats_bindings,ALL_DISTINCT] at hd
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,hMap] <;> grind

theorem buildPair {e : sem_env v} {P1 P2 : v → Prop} {x1 x2 : exp}

    (h1 : Eval e x1 P1) (h2 : Eval e x2 P2) :
    Eval e (Con none [x1,x2]) (fun z => ∃ u1 u2, z = Conv none [u1,u2] ∧ P1 u1 ∧ P2 u2) := by
  apply Eval_Con_NONE _ _ [(P1,x1),(P2,x2)]
  refine ⟨⟨h1,h2,trivial⟩,?_⟩
  intro xs hs
  obtain _ | ⟨u1,xs⟩ := xs
  · simp [LIST_REL] at hs
  obtain _ | ⟨u2,xs⟩ := xs
  · simp [LIST_REL] at hs
  cases xs <;> simp [LIST_REL] at hs
  exact ⟨u1,u2,rfl,hs⟩

theorem matchPair {e : sem_env v} {x bPair : exp} {Q : v → Prop}
    {P1 P2 : v → Prop} {n1 n2 : mlstring}
    (hx : Eval e x (fun z => ∃ u1 u2, z = Conv none [u1,u2] ∧ P1 u1 ∧ P2 u2))

    (hd : ALL_DISTINCT (pat_bindings (Pcon none [Pvar n1,Pvar n2])))
    (h : ∀ u1 u2, P1 u1 → P2 u2 →
      Eval {e with v := nsAppend (alist_to_ns [(n2,u2),(n1,u1)]) e.v} bPair Q) :
    Eval e (Mat x [(Pcon none [Pvar n1,Pvar n2],bPair)]) Q := by
  apply Aux.M5PartA.matEval hx
  rintro _ ⟨u1,u2,rfl,h1,h2⟩ s
  refine ⟨?_,_,_,h u1 u2 h1 h2,?_⟩
  all_goals
    simp [pat_bindings,pats_bindings,ALL_DISTINCT] at hd
    simp [MAP,can_pmatch_all,evaluate.evaluate_match,pmatch,pmatch_list,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT] <;> grind

theorem orderEqType : EqualityType ORDERING_TYPE := by
  refine ⟨?_,?_,?_⟩
  · rintro x _ rfl
    cases x <;> simp [ORDERING_v,no_closures]
  · rintro x _ y _ ⟨rfl,rfl⟩
    cases x <;> cases y <;> simp [ORDERING_v]
  · rintro x _ y _ ⟨rfl,rfl⟩
    cases x <;> cases y <;> simp [ORDERING_v,types_match,types_match_list,ctor_same_type,same_type]

theorem orderCases (o : ordering) : o = LESS ∨ o = EQUAL ∨ o = GREATER := by
  cases o <;> simp

theorem provesize (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : Tree α β) :
    (mArrow (BALANCED_MAP_TYPE A B tv6) (NUM (balanced_map.size tv6))) size_1_v := by
  intro _; apply closureEval; intro uv6 hv6
  cases tv6 with
  | Tip =>
    apply matchTip  (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := NUM) (a := 0) ?_ ?_
    · exact (Eval_Val_NUM _ 0)
    · rw [balanced_map.size]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    refine mCast (P := NUM) (a := tv5) ?_ ?_
    · exact (mVar hv5 (by rw [shortLookup]; rfl))
    · rw [balanced_map.size]

theorem provesingleton (A : α → v → Prop) (B : β → v → Prop)
    (tv1 : α) (tv2 : β) :
    (mArrow (A tv1) (mArrow (B tv2) (BALANCED_MAP_TYPE A B (balanced_map.singleton tv1 tv2)))) singleton_v := by
  intro _; apply closureEval; intro uv1 hv1
  apply mLam; intro uv2 hv2
  refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 1 tv1 tv2 Tip Tip)) ?_ ?_
  · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv1 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) ))
  · rw [balanced_map.singleton]

theorem provebin (A : α → v → Prop) (B : β → v → Prop)
    (tv1 : α) (tv4 : β) (tv2 : Tree α β) (tv3 : Tree α β) :
    (mArrow (A tv1) (mArrow (B tv4) (mArrow (BALANCED_MAP_TYPE A B tv2) (mArrow (BALANCED_MAP_TYPE A B tv3) (BALANCED_MAP_TYPE A B (balanced_map.bin tv1 tv4 tv2 tv3)))))) bin_v := by
  intro _; apply closureEval; intro uv1 hv1
  apply mLam; intro uv4 hv4
  apply mLam; intro uv2 hv2
  apply mLam; intro uv3 hv3
  refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (((balanced_map.size tv2) + (balanced_map.size tv3)) + 1) tv1 tv4 tv2 tv3)) ?_ ?_
  · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ ((balanced_map.size tv2) + (balanced_map.size tv3)) 1 (Eval_NUM_ADD _ _ _ (balanced_map.size tv2) (balanced_map.size tv3) (mApp (mVar (provesize A B tv2) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv3) (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)))) (Eval_Val_NUM _ 1)) (mVar hv1 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)))
  · simp [bin,Nat.add_comm,Nat.add_assoc]

theorem provebalanceL (A : α → v → Prop) (B : β → v → Prop)
    (tv41 : α) (tv42 : β) (tv43 : Tree α β) (tv44 : Tree α β) :
    (mArrow (A tv41) (mArrow (B tv42) (mArrow (BALANCED_MAP_TYPE A B tv43) (mArrow (BALANCED_MAP_TYPE A B tv44) (BALANCED_MAP_TYPE A B (balanced_map.balanceL tv41 tv42 tv43 tv44)))))) balancel_v := by
  intro _; apply closureEval; intro uv41 hv41
  apply mLam; intro uv42 hv42
  apply mLam; intro uv43 hv43
  apply mLam; intro uv44 hv44
  cases tv43 with
  | Tip =>
    apply matchTip  (mVar hv43 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    cases tv44 with
    | Tip =>
      apply matchTip  (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 1 tv41 tv42 Tip Tip)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) ))
      · simp [balanced_map.balanceL,bin,size,Nat.add_comm]
    | Bin tv5 tv4 tv3 tv2 tv1 =>
      apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv5) tv41 tv42 Tip (Bin tv5 tv4 tv3 tv2 tv1))) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv5 (Eval_Val_NUM _ 1) (mVar hv5 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))))
      · simp [balanced_map.balanceL,bin,size,Nat.add_comm]
  | Bin tv40 tv39 tv38 tv37 tv36 =>
    apply matchBin (P1 := NUM tv40) (P2 := A tv39) (P3 := B tv38) (P4 := BALANCED_MAP_TYPE A B tv37) (P5 := BALANCED_MAP_TYPE A B tv36) (mVar hv43 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv40 uv39 uv38 uv37 uv36 hv40 hv39 hv38 hv37 hv36
    cases tv44 with
    | Tip =>
      apply matchTip  (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      cases tv37 with
      | Tip =>
        apply matchTip  (mVar hv37 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
        cases tv36 with
        | Tip =>
          apply matchTip  (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 2 tv41 tv42 (Bin tv40 tv39 tv38 Tip Tip) Tip)) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 2) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )) (buildTip (by rw [shortLookup]; rfl) ))
          · simp [balanced_map.balanceL,size]
        | Bin tv10 tv9 tv8 tv7 tv6 =>
          apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 3 tv9 tv8 (Bin 1 tv39 tv38 Tip Tip) (Bin 1 tv41 tv42 Tip Tip))) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 3) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )))
          · simp [balanced_map.balanceL,balanced_map.singleton,size]
      | Bin tv20 tv19 tv18 tv17 tv16 =>
        apply matchBin (P1 := NUM tv20) (P2 := A tv19) (P3 := B tv18) (P4 := BALANCED_MAP_TYPE A B tv17) (P5 := BALANCED_MAP_TYPE A B tv16) (mVar hv37 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
        intro uv20 uv19 uv18 uv17 uv16 hv20 hv19 hv18 hv17 hv16
        cases tv36 with
        | Tip =>
          apply matchTip  (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 3 tv39 tv38 (Bin tv20 tv19 tv18 tv17 tv16) (Bin 1 tv41 tv42 Tip Tip))) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 3) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )))
          · simp [balanced_map.balanceL,balanced_map.singleton,size]
        | Bin tv15 tv14 tv13 tv12 tv11 =>
          apply matchBin (P1 := NUM tv15) (P2 := A tv14) (P3 := B tv13) (P4 := BALANCED_MAP_TYPE A B tv12) (P5 := BALANCED_MAP_TYPE A B tv11) (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv15 uv14 uv13 uv12 uv11 hv15 hv14 hv13 hv12 hv11
          apply ifEval (Eval_NUM_LESS _ _ _ tv15 (ratio * tv20) (mVar hv15 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ ratio tv20 (mVar (P := NUM ratio) (x := ratio_v) rfl (by rw [shortLookup]; rfl)) (mVar hv20 (by rw [shortLookup]; rfl))))
          · intro hcond1
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv40) tv39 tv38 (Bin tv20 tv19 tv18 tv17 tv16) (Bin (1 + tv15) tv41 tv42 (Bin tv15 tv14 tv13 tv12 tv11) Tip))) ?_ ?_
            · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv15 (Eval_Val_NUM _ 1) (mVar hv15 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (buildTip (by rw [shortLookup]; rfl) )))
            · simp [balanced_map.balanceL,size,Nat.add_comm,Nat.add_left_comm,hcond1]
          · intro hcond1
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv40) tv14 tv13 (Bin ((1 + tv20) + (balanced_map.size tv12)) tv39 tv38 (Bin tv20 tv19 tv18 tv17 tv16) tv12) (Bin (1 + (balanced_map.size tv11)) tv41 tv42 tv11 Tip))) ?_ ?_
            · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv20) (balanced_map.size tv12) (Eval_NUM_ADD _ _ _ 1 tv20 (Eval_Val_NUM _ 1) (mVar hv20 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv12) (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl)))) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 (balanced_map.size tv11) (Eval_Val_NUM _ 1) (mApp (mVar (provesize A B tv11) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl)))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) )))
            · simp [balanced_map.balanceL,size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,hcond1]
    | Bin tv35 tv34 tv33 tv32 tv31 =>
      apply matchBin (P1 := NUM tv35) (P2 := A tv34) (P3 := B tv33) (P4 := BALANCED_MAP_TYPE A B tv32) (P5 := BALANCED_MAP_TYPE A B tv31) (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv35 uv34 uv33 uv32 uv31 hv35 hv34 hv33 hv32 hv31
      apply ifEval (Eval_NUM_GREATER _ _ _ tv40 (delta * tv35) (mVar hv40 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ delta tv35 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv35 (by rw [shortLookup]; rfl))))
      · intro hcond2
        cases tv37 with
        | Tip =>
          apply matchTip  (mVar hv37 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
          · exact (buildTip (by rw [shortLookup]; rfl) )
          · cases tv36 <;> simp [balanceL,size,hcond2]
        | Bin tv30 tv29 tv28 tv27 tv26 =>
          apply matchBin (P1 := NUM tv30) (P2 := A tv29) (P3 := B tv28) (P4 := BALANCED_MAP_TYPE A B tv27) (P5 := BALANCED_MAP_TYPE A B tv26) (mVar hv37 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv30 uv29 uv28 uv27 uv26 hv30 hv29 hv28 hv27 hv26
          cases tv36 with
          | Tip =>
            apply matchTip  (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
            · exact (buildTip (by rw [shortLookup]; rfl) )
            · simp [balanced_map.balanceL,size,hcond2]
          | Bin tv25 tv24 tv23 tv22 tv21 =>
            apply matchBin (P1 := NUM tv25) (P2 := A tv24) (P3 := B tv23) (P4 := BALANCED_MAP_TYPE A B tv22) (P5 := BALANCED_MAP_TYPE A B tv21) (mVar hv36 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
            intro uv25 uv24 uv23 uv22 uv21 hv25 hv24 hv23 hv22 hv21
            apply ifEval (Eval_NUM_LESS _ _ _ tv25 (ratio * tv30) (mVar hv25 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ ratio tv30 (mVar (P := NUM ratio) (x := ratio_v) rfl (by rw [shortLookup]; rfl)) (mVar hv30 (by rw [shortLookup]; rfl))))
            · intro hcond3
              refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv39 tv38 (Bin tv30 tv29 tv28 tv27 tv26) (Bin ((1 + tv35) + tv25) tv41 tv42 (Bin tv25 tv24 tv23 tv22 tv21) (Bin tv35 tv34 tv33 tv32 tv31)))) ?_ ?_
              · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv35) tv25 (Eval_NUM_ADD _ _ _ 1 tv35 (Eval_Val_NUM _ 1) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv25 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv35 (by rw [shortLookup]; rfl)) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (mVar hv32 (by rw [shortLookup]; rfl)) (mVar hv31 (by rw [shortLookup]; rfl)))))
              · simp [balanced_map.balanceL,size,Nat.add_comm,Nat.add_left_comm,hcond2,hcond3]
            · intro hcond3
              refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv24 tv23 (Bin ((1 + tv30) + (balanced_map.size tv22)) tv39 tv38 (Bin tv30 tv29 tv28 tv27 tv26) tv22) (Bin ((1 + tv35) + (balanced_map.size tv21)) tv41 tv42 tv21 (Bin tv35 tv34 tv33 tv32 tv31)))) ?_ ?_
              · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv24 (by rw [shortLookup]; rfl)) (mVar hv23 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv30) (balanced_map.size tv22) (Eval_NUM_ADD _ _ _ 1 tv30 (Eval_Val_NUM _ 1) (mVar hv30 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv22) (by rw [shortLookup]; rfl)) (mVar hv22 (by rw [shortLookup]; rfl)))) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv22 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv35) (balanced_map.size tv21) (Eval_NUM_ADD _ _ _ 1 tv35 (Eval_Val_NUM _ 1) (mVar hv35 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv21) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv35 (by rw [shortLookup]; rfl)) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (mVar hv32 (by rw [shortLookup]; rfl)) (mVar hv31 (by rw [shortLookup]; rfl)))))
              · simp [balanced_map.balanceL,size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,hcond2,hcond3]
      · intro hcond2
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv41 tv42 (Bin tv40 tv39 tv38 tv37 tv36) (Bin tv35 tv34 tv33 tv32 tv31))) ?_ ?_
        · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv35 (by rw [shortLookup]; rfl)) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (mVar hv32 (by rw [shortLookup]; rfl)) (mVar hv31 (by rw [shortLookup]; rfl))))
        · simp [balanced_map.balanceL,bin,size,Nat.add_comm,Nat.add_left_comm,hcond2]

theorem provebalanceR (A : α → v → Prop) (B : β → v → Prop)
    (tv41 : α) (tv42 : β) (tv43 : Tree α β) (tv44 : Tree α β) :
    (mArrow (A tv41) (mArrow (B tv42) (mArrow (BALANCED_MAP_TYPE A B tv43) (mArrow (BALANCED_MAP_TYPE A B tv44) (BALANCED_MAP_TYPE A B (balanced_map.balanceR tv41 tv42 tv43 tv44)))))) balancer_v := by
  intro _; apply closureEval; intro uv41 hv41
  apply mLam; intro uv42 hv42
  apply mLam; intro uv43 hv43
  apply mLam; intro uv44 hv44
  cases tv43 with
  | Tip =>
    apply matchTip  (mVar hv43 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    cases tv44 with
    | Tip =>
      apply matchTip  (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 1 tv41 tv42 Tip Tip)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) ))
      · simp [balanced_map.balanceR,bin,size,Nat.add_comm]
    | Bin tv20 tv19 tv18 tv17 tv16 =>
      apply matchBin (P1 := NUM tv20) (P2 := A tv19) (P3 := B tv18) (P4 := BALANCED_MAP_TYPE A B tv17) (P5 := BALANCED_MAP_TYPE A B tv16) (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv20 uv19 uv18 uv17 uv16 hv20 hv19 hv18 hv17 hv16
      cases tv17 with
      | Tip =>
        apply matchTip  (mVar hv17 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
        cases tv16 with
        | Tip =>
          apply matchTip  (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 2 tv41 tv42 Tip (Bin tv20 tv19 tv18 Tip Tip))) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 2) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )))
          · simp [balanced_map.balanceR,size]
        | Bin tv5 tv4 tv3 tv2 tv1 =>
          apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 3 tv19 tv18 (Bin 1 tv41 tv42 Tip Tip) (Bin tv5 tv4 tv3 tv2 tv1))) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 3) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))))
          · simp [balanced_map.balanceR,balanced_map.singleton,size]
      | Bin tv15 tv14 tv13 tv12 tv11 =>
        apply matchBin (P1 := NUM tv15) (P2 := A tv14) (P3 := B tv13) (P4 := BALANCED_MAP_TYPE A B tv12) (P5 := BALANCED_MAP_TYPE A B tv11) (mVar hv17 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
        intro uv15 uv14 uv13 uv12 uv11 hv15 hv14 hv13 hv12 hv11
        cases tv16 with
        | Tip =>
          apply matchTip  (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin 3 tv14 tv13 (Bin 1 tv41 tv42 Tip Tip) (Bin 1 tv19 tv18 Tip Tip))) ?_ ?_
          · exact (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 3) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )) (buildBin (by rw [shortLookup]; rfl) (Eval_Val_NUM _ 1) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildTip (by rw [shortLookup]; rfl) )))
          · simp [balanced_map.balanceR,balanced_map.singleton,size]
        | Bin tv10 tv9 tv8 tv7 tv6 =>
          apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
          apply ifEval (Eval_NUM_LESS _ _ _ tv15 (ratio * tv10) (mVar hv15 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ ratio tv10 (mVar (P := NUM ratio) (x := ratio_v) rfl (by rw [shortLookup]; rfl)) (mVar hv10 (by rw [shortLookup]; rfl))))
          · intro hcond1
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv20) tv19 tv18 (Bin (1 + tv15) tv41 tv42 Tip (Bin tv15 tv14 tv13 tv12 tv11)) (Bin tv10 tv9 tv8 tv7 tv6))) ?_ ?_
            · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv20 (Eval_Val_NUM _ 1) (mVar hv20 (by rw [shortLookup]; rfl))) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv15 (Eval_Val_NUM _ 1) (mVar hv15 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildBin (by rw [shortLookup]; rfl) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))))
            · simp [balanced_map.balanceR,size,Nat.add_comm,Nat.add_left_comm,hcond1]
          · intro hcond1
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv20) tv14 tv13 (Bin (1 + (balanced_map.size tv12)) tv41 tv42 Tip tv12) (Bin ((1 + tv10) + (balanced_map.size tv11)) tv19 tv18 tv11 (Bin tv10 tv9 tv8 tv7 tv6)))) ?_ ?_
            · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv20 (Eval_Val_NUM _ 1) (mVar hv20 (by rw [shortLookup]; rfl))) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 (balanced_map.size tv12) (Eval_Val_NUM _ 1) (mApp (mVar (provesize A B tv12) (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl)))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (mVar hv12 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv10) (balanced_map.size tv11) (Eval_NUM_ADD _ _ _ 1 tv10 (Eval_Val_NUM _ 1) (mVar hv10 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv11) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl)))) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))))
            · simp [balanced_map.balanceR,size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,hcond1]
  | Bin tv40 tv39 tv38 tv37 tv36 =>
    apply matchBin (P1 := NUM tv40) (P2 := A tv39) (P3 := B tv38) (P4 := BALANCED_MAP_TYPE A B tv37) (P5 := BALANCED_MAP_TYPE A B tv36) (mVar hv43 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv40 uv39 uv38 uv37 uv36 hv40 hv39 hv38 hv37 hv36
    cases tv44 with
    | Tip =>
      apply matchTip  (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin (1 + tv40) tv41 tv42 (Bin tv40 tv39 tv38 tv37 tv36) Tip)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl))) (buildTip (by rw [shortLookup]; rfl) ))
      · simp [balanced_map.balanceR,bin,size,Nat.add_comm,Nat.add_left_comm]
    | Bin tv35 tv34 tv33 tv32 tv31 =>
      apply matchBin (P1 := NUM tv35) (P2 := A tv34) (P3 := B tv33) (P4 := BALANCED_MAP_TYPE A B tv32) (P5 := BALANCED_MAP_TYPE A B tv31) (mVar hv44 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv35 uv34 uv33 uv32 uv31 hv35 hv34 hv33 hv32 hv31
      apply ifEval (Eval_NUM_GREATER _ _ _ tv35 (delta * tv40) (mVar hv35 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ delta tv40 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv40 (by rw [shortLookup]; rfl))))
      · intro hcond2
        cases tv32 with
        | Tip =>
          apply matchTip  (mVar hv32 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
          · exact (buildTip (by rw [shortLookup]; rfl) )
          · cases tv31 <;> simp [balanceR,size,hcond2]
        | Bin tv30 tv29 tv28 tv27 tv26 =>
          apply matchBin (P1 := NUM tv30) (P2 := A tv29) (P3 := B tv28) (P4 := BALANCED_MAP_TYPE A B tv27) (P5 := BALANCED_MAP_TYPE A B tv26) (mVar hv32 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv30 uv29 uv28 uv27 uv26 hv30 hv29 hv28 hv27 hv26
          cases tv31 with
          | Tip =>
            apply matchTip  (mVar hv31 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
            refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
            · exact (buildTip (by rw [shortLookup]; rfl) )
            · simp [balanced_map.balanceR,size,hcond2]
          | Bin tv25 tv24 tv23 tv22 tv21 =>
            apply matchBin (P1 := NUM tv25) (P2 := A tv24) (P3 := B tv23) (P4 := BALANCED_MAP_TYPE A B tv22) (P5 := BALANCED_MAP_TYPE A B tv21) (mVar hv31 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
            intro uv25 uv24 uv23 uv22 uv21 hv25 hv24 hv23 hv22 hv21
            apply ifEval (Eval_NUM_LESS _ _ _ tv30 (ratio * tv25) (mVar hv30 (by rw [shortLookup]; rfl)) (Eval_NUM_MULT _ _ _ ratio tv25 (mVar (P := NUM ratio) (x := ratio_v) rfl (by rw [shortLookup]; rfl)) (mVar hv25 (by rw [shortLookup]; rfl))))
            · intro hcond3
              refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv34 tv33 (Bin ((1 + tv40) + tv30) tv41 tv42 (Bin tv40 tv39 tv38 tv37 tv36) (Bin tv30 tv29 tv28 tv27 tv26)) (Bin tv25 tv24 tv23 tv22 tv21))) ?_ ?_
              · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv30 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv30 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl))) (mVar hv32 (by rw [shortLookup]; rfl))) (mVar hv31 (by rw [shortLookup]; rfl)))
              · simp [balanced_map.balanceR,size,Nat.add_comm,Nat.add_left_comm,hcond2,hcond3]
            · intro hcond3
              refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv29 tv28 (Bin ((1 + tv40) + (balanced_map.size tv27)) tv41 tv42 (Bin tv40 tv39 tv38 tv37 tv36) tv27) (Bin ((1 + tv25) + (balanced_map.size tv26)) tv34 tv33 tv26 (Bin tv25 tv24 tv23 tv22 tv21)))) ?_ ?_
              · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv29 (by rw [shortLookup]; rfl)) (mVar hv28 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) (balanced_map.size tv27) (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv27) (by rw [shortLookup]; rfl)) (mVar hv27 (by rw [shortLookup]; rfl)))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl))) (mVar hv27 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv25) (balanced_map.size tv26) (Eval_NUM_ADD _ _ _ 1 tv25 (Eval_Val_NUM _ 1) (mVar hv25 (by rw [shortLookup]; rfl))) (mApp (mVar (provesize A B tv26) (by rw [shortLookup]; rfl)) (mVar hv26 (by rw [shortLookup]; rfl)))) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (mVar hv26 (by rw [shortLookup]; rfl)) (mVar hv31 (by rw [shortLookup]; rfl))))
              · simp [balanced_map.balanceR,size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,hcond2,hcond3]
      · intro hcond2
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin ((1 + tv40) + tv35) tv41 tv42 (Bin tv40 tv39 tv38 tv37 tv36) (Bin tv35 tv34 tv33 tv32 tv31))) ?_ ?_
        · exact (buildBin (by rw [shortLookup]; rfl) (Eval_NUM_ADD _ _ _ (1 + tv40) tv35 (Eval_NUM_ADD _ _ _ 1 tv40 (Eval_Val_NUM _ 1) (mVar hv40 (by rw [shortLookup]; rfl))) (mVar hv35 (by rw [shortLookup]; rfl))) (mVar hv41 (by rw [shortLookup]; rfl)) (mVar hv42 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv40 (by rw [shortLookup]; rfl)) (mVar hv39 (by rw [shortLookup]; rfl)) (mVar hv38 (by rw [shortLookup]; rfl)) (mVar hv37 (by rw [shortLookup]; rfl)) (mVar hv36 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv35 (by rw [shortLookup]; rfl)) (mVar hv34 (by rw [shortLookup]; rfl)) (mVar hv33 (by rw [shortLookup]; rfl)) (mVar hv32 (by rw [shortLookup]; rfl)) (mVar hv31 (by rw [shortLookup]; rfl))))
        · simp [balanced_map.balanceR,bin,size,Nat.add_comm,Nat.add_left_comm,hcond2]

theorem proveinsertMin (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : α) (tv8 : β) (tv7 : Tree α β) :
    (mArrow (A tv6) (mArrow (B tv8) (mArrow (BALANCED_MAP_TYPE A B tv7) (BALANCED_MAP_TYPE A B (balanced_map.insertMin tv6 tv8 tv7))))) insertmin_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv8 hv8
  apply mLam; intro uv7 hv7
  cases eqv7 : tv7 with
  | Tip =>
    rw [eqv7] at hv7
    apply matchTip  (mVar hv7 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.singleton tv6 tv8)) ?_ ?_
    · exact (mApp (mApp (mVar (provesingleton A B tv6 tv8) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.insertMin]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv7] at hv7
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv7 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv4 tv3 (balanced_map.insertMin tv6 tv8 tv2) tv1)) ?_ ?_
    · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv4 tv3 (balanced_map.insertMin tv6 tv8 tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (proveinsertMin A B tv6 tv8 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.insertMin]
termination_by sizeOf tv7
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem proveinsertMax (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : α) (tv8 : β) (tv7 : Tree α β) :
    (mArrow (A tv6) (mArrow (B tv8) (mArrow (BALANCED_MAP_TYPE A B tv7) (BALANCED_MAP_TYPE A B (balanced_map.insertMax tv6 tv8 tv7))))) insertmax_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv8 hv8
  apply mLam; intro uv7 hv7
  cases eqv7 : tv7 with
  | Tip =>
    rw [eqv7] at hv7
    apply matchTip  (mVar hv7 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.singleton tv6 tv8)) ?_ ?_
    · exact (mApp (mApp (mVar (provesingleton A B tv6 tv8) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.insertMax]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv7] at hv7
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv7 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv4 tv3 tv2 (balanced_map.insertMax tv6 tv8 tv1))) ?_ ?_
    · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv4 tv3 tv2 (balanced_map.insertMax tv6 tv8 tv1)) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (proveinsertMax A B tv6 tv8 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
    · rw [balanced_map.insertMax]
termination_by sizeOf tv7
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provedeleteFindMin [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv14 : Tree α β) (hne : tv14 ≠ Tip) :
    (mArrow (BALANCED_MAP_TYPE A B tv14) (PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMin tv14))) deletefindmin_v := by
  apply mRec; intro uv14 hv14
  cases eqv14 : tv14 with
  | Tip =>
    rw [eqv14] at hv14
    simp_all
  | Bin tv13 tv12 tv11 tv10 tv9 =>
    rw [eqv14] at hv14
    apply matchBin (P1 := NUM tv13) (P2 := A tv12) (P3 := B tv11) (P4 := BALANCED_MAP_TYPE A B tv10) (P5 := BALANCED_MAP_TYPE A B tv9) (mVar hv14 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv13 uv12 uv11 uv10 uv9 hv13 hv12 hv11 hv10 hv9
    cases eqv10 : tv10 with
    | Tip =>
      rw [eqv10] at hv10
      apply matchTip  (mVar hv10 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B)) (a := ((tv12,tv11),tv9)) ?_ ?_
      · exact (buildPair (buildPair (mVar hv12 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.deleteFindMin]; simp
    | Bin tv8 tv7 tv6 tv5 tv4 =>
      rw [eqv10] at hv10
      apply matchBin (P1 := NUM tv8) (P2 := A tv7) (P3 := B tv6) (P4 := BALANCED_MAP_TYPE A B tv5) (P5 := BALANCED_MAP_TYPE A B tv4) (mVar hv10 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv8 uv7 uv6 uv5 uv4 hv8 hv7 hv6 hv5 hv4
      apply mLet (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4))) (mApp (mVar (provedeleteFindMin A B (Bin tv8 tv7 tv6 tv5 tv4) (by simp)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)))); intro uv3 hv3
      apply matchPair (P1 := PAIR_TYPE A B (balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4)).1) (P2 := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4)).2) (mVar hv3 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
      intro uv2 uv1 hv2 hv1
      refine mCast (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B)) (a := ((balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4)).1,(balanced_map.balanceR tv12 tv11 (balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4)).2 tv9))) ?_ ?_
      · exact (buildPair (mVar hv2 (by rw [shortLookup]; rfl)) (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv12 tv11 (balanced_map.deleteFindMin (Bin tv8 tv7 tv6 tv5 tv4)).2 tv9) (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.deleteFindMin]; simp
termination_by sizeOf tv14
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provedeleteFindMax [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv14 : Tree α β) (hne : tv14 ≠ Tip) :
    (mArrow (BALANCED_MAP_TYPE A B tv14) (PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMax tv14))) deletefindmax_v := by
  apply mRec; intro uv14 hv14
  cases eqv14 : tv14 with
  | Tip =>
    rw [eqv14] at hv14
    simp_all
  | Bin tv13 tv12 tv11 tv10 tv9 =>
    rw [eqv14] at hv14
    apply matchBin (P1 := NUM tv13) (P2 := A tv12) (P3 := B tv11) (P4 := BALANCED_MAP_TYPE A B tv10) (P5 := BALANCED_MAP_TYPE A B tv9) (mVar hv14 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv13 uv12 uv11 uv10 uv9 hv13 hv12 hv11 hv10 hv9
    cases eqv9 : tv9 with
    | Tip =>
      rw [eqv9] at hv9
      apply matchTip  (mVar hv9 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B)) (a := ((tv12,tv11),tv10)) ?_ ?_
      · exact (buildPair (buildPair (mVar hv12 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv10 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.deleteFindMax]; simp
    | Bin tv8 tv7 tv6 tv5 tv4 =>
      rw [eqv9] at hv9
      apply matchBin (P1 := NUM tv8) (P2 := A tv7) (P3 := B tv6) (P4 := BALANCED_MAP_TYPE A B tv5) (P5 := BALANCED_MAP_TYPE A B tv4) (mVar hv9 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv8 uv7 uv6 uv5 uv4 hv8 hv7 hv6 hv5 hv4
      apply mLet (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4))) (mApp (mVar (provedeleteFindMax A B (Bin tv8 tv7 tv6 tv5 tv4) (by simp)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)))); intro uv3 hv3
      apply matchPair (P1 := PAIR_TYPE A B (balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4)).1) (P2 := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4)).2) (mVar hv3 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
      intro uv2 uv1 hv2 hv1
      refine mCast (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B)) (a := ((balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4)).1,(balanced_map.balanceL tv12 tv11 tv10 (balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4)).2))) ?_ ?_
      · exact (buildPair (mVar hv2 (by rw [shortLookup]; rfl)) (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv12 tv11 tv10 (balanced_map.deleteFindMax (Bin tv8 tv7 tv6 tv5 tv4)).2) (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv10 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.deleteFindMax]; simp
termination_by sizeOf tv14
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem proveglue [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv23 : Tree α β) (tv24 : Tree α β) :
    (mArrow (BALANCED_MAP_TYPE A B tv23) (mArrow (BALANCED_MAP_TYPE A B tv24) (BALANCED_MAP_TYPE A B (balanced_map.glue tv23 tv24)))) glue_v := by
  intro _; apply closureEval; intro uv23 hv23
  apply mLam; intro uv24 hv24
  cases tv23 with
  | Tip =>
    apply matchTip  (mVar hv23 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv24) ?_ ?_
    · exact (mVar hv24 (by rw [shortLookup]; rfl))
    · simp [glue]
  | Bin tv22 tv21 tv20 tv19 tv18 =>
    apply matchBin (P1 := NUM tv22) (P2 := A tv21) (P3 := B tv20) (P4 := BALANCED_MAP_TYPE A B tv19) (P5 := BALANCED_MAP_TYPE A B tv18) (mVar hv23 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv22 uv21 uv20 uv19 uv18 hv22 hv21 hv20 hv19 hv18
    cases tv24 with
    | Tip =>
      apply matchTip  (mVar hv24 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv22 tv21 tv20 tv19 tv18)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv22 (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)))
      · simp [glue]
    | Bin tv17 tv16 tv15 tv14 tv13 =>
      apply matchBin (P1 := NUM tv17) (P2 := A tv16) (P3 := B tv15) (P4 := BALANCED_MAP_TYPE A B tv14) (P5 := BALANCED_MAP_TYPE A B tv13) (mVar hv24 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv17 uv16 uv15 uv14 uv13 hv17 hv16 hv15 hv14 hv13
      apply ifEval (Eval_NUM_GREATER _ _ _ (balanced_map.size (Bin tv22 tv21 tv20 tv19 tv18)) (balanced_map.size (Bin tv17 tv16 tv15 tv14 tv13)) (mApp (mVar (provesize A B (Bin tv22 tv21 tv20 tv19 tv18)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv22 (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)))) (mApp (mVar (provesize A B (Bin tv17 tv16 tv15 tv14 tv13)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl)) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)))))
      · intro hcond1
        apply mLet (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18))) (mApp (mVar (provedeleteFindMax A B (Bin tv22 tv21 tv20 tv19 tv18) (by simp)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv22 (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)))); intro uv6 hv6
        apply matchPair (P1 := PAIR_TYPE A B (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1) (P2 := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).2) (mVar hv6 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
        intro uv5 uv4 hv5 hv4
        apply mApp (P := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).2) _ (mVar hv4 (by rw [shortLookup]; rfl))
        apply matchPair (P1 := A (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.1) (P2 := B (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.2) (mVar hv5 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
        intro uv3 uv2 hv3 hv2
        apply mLam; intro uv1 hv1
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.1 (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.2 (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).2 (Bin tv17 tv16 tv15 tv14 tv13))) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.1 (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).1.2 (balanced_map.deleteFindMax (Bin tv22 tv21 tv20 tv19 tv18)).2 (Bin tv17 tv16 tv15 tv14 tv13)) (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl)) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl))))
        · simp [glue,hcond1]
      · intro hcond1
        apply mLet (P := PAIR_TYPE (PAIR_TYPE A B) (BALANCED_MAP_TYPE A B) (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13))) (mApp (mVar (provedeleteFindMin A B (Bin tv17 tv16 tv15 tv14 tv13) (by simp)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv17 (by rw [shortLookup]; rfl)) (mVar hv16 (by rw [shortLookup]; rfl)) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)))); intro uv12 hv12
        apply matchPair (P1 := PAIR_TYPE A B (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1) (P2 := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).2) (mVar hv12 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
        intro uv11 uv10 hv11 hv10
        apply mApp (P := BALANCED_MAP_TYPE A B (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).2) _ (mVar hv10 (by rw [shortLookup]; rfl))
        apply matchPair (P1 := A (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.1) (P2 := B (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.2) (mVar hv11 (by rw [shortLookup]; rfl))  (by apply mBound; decide)
        intro uv9 uv8 hv9 hv8
        apply mLam; intro uv7 hv7
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.1 (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.2 (Bin tv22 tv21 tv20 tv19 tv18) (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).2)) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.1 (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).1.2 (Bin tv22 tv21 tv20 tv19 tv18) (balanced_map.deleteFindMin (Bin tv17 tv16 tv15 tv14 tv13)).2) (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv22 (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl)) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)))) (mVar hv7 (by rw [shortLookup]; rfl)))
        · simp [glue,hcond1]

theorem provelink (A : α → v → Prop) (B : β → v → Prop)
    (tv11 : α) (tv12 : β) (tv13 : Tree α β) (tv14 : Tree α β) :
    (mArrow (A tv11) (mArrow (B tv12) (mArrow (BALANCED_MAP_TYPE A B tv13) (mArrow (BALANCED_MAP_TYPE A B tv14) (BALANCED_MAP_TYPE A B (balanced_map.link tv11 tv12 tv13 tv14)))))) link_v := by
  apply mRec; intro uv11 hv11
  apply mLam; intro uv12 hv12
  apply mLam; intro uv13 hv13
  apply mLam; intro uv14 hv14
  cases eqv13 : tv13 with
  | Tip =>
    rw [eqv13] at hv13
    apply matchTip  (mVar hv13 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.insertMin tv11 tv12 tv14)) ?_ ?_
    · exact (mApp (mApp (mApp (mVar (proveinsertMin A B tv11 tv12 tv14) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (mVar hv14 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.link] <;> simp []
  | Bin tv10 tv9 tv8 tv7 tv6 =>
    rw [eqv13] at hv13
    apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv13 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
    cases eqv14 : tv14 with
    | Tip =>
      rw [eqv14] at hv14
      apply matchTip  (mVar hv14 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.insertMax tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6))) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (proveinsertMax A B tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6)) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.link] <;> simp []
    | Bin tv5 tv4 tv3 tv2 tv1 =>
      rw [eqv14] at hv14
      apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv14 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
      apply ifEval (Eval_NUM_LESS _ _ _ (delta * tv10) tv5 (Eval_NUM_MULT _ _ _ delta tv10 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv10 (by rw [shortLookup]; rfl))) (mVar hv5 (by rw [shortLookup]; rfl)))
      · intro hcond1
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv4 tv3 (balanced_map.link tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6) tv2) tv1)) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv4 tv3 (balanced_map.link tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6) tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provelink A B tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6) tv2) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
        · rw [balanced_map.link] <;> simp [hcond1]
      · intro hcond1
        apply ifEval (Eval_NUM_LESS _ _ _ (delta * tv5) tv10 (Eval_NUM_MULT _ _ _ delta tv5 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv5 (by rw [shortLookup]; rfl))) (mVar hv10 (by rw [shortLookup]; rfl)))
        · intro hcond2
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv9 tv8 tv7 (balanced_map.link tv11 tv12 tv6 (Bin tv5 tv4 tv3 tv2 tv1)))) ?_ ?_
          · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv9 tv8 tv7 (balanced_map.link tv11 tv12 tv6 (Bin tv5 tv4 tv3 tv2 tv1))) (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provelink A B tv11 tv12 tv6 (Bin tv5 tv4 tv3 tv2 tv1)) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))))
          · rw [balanced_map.link] <;> simp [hcond1,hcond2]
        · intro hcond2
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.bin tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6) (Bin tv5 tv4 tv3 tv2 tv1))) ?_ ?_
          · exact (mApp (mApp (mApp (mApp (mVar (provebin A B tv11 tv12 (Bin tv10 tv9 tv8 tv7 tv6) (Bin tv5 tv4 tv3 tv2 tv1)) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv12 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))))
          · rw [balanced_map.link] <;> simp [hcond1,hcond2]
termination_by sizeOf tv13 + sizeOf tv14
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provelink2 [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv11 : Tree α β) (tv12 : Tree α β) :
    (mArrow (BALANCED_MAP_TYPE A B tv11) (mArrow (BALANCED_MAP_TYPE A B tv12) (BALANCED_MAP_TYPE A B (balanced_map.link2 tv11 tv12)))) link2_v := by
  apply mRec; intro uv11 hv11
  apply mLam; intro uv12 hv12
  cases eqv12 : tv12 with
  | Tip =>
    rw [eqv12] at hv12
    apply matchTip  (mVar hv12 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv11) ?_ ?_
    · exact (mVar hv11 (by rw [shortLookup]; rfl))
    · cases tv11 <;> simp [link2]
  | Bin tv10 tv9 tv8 tv7 tv6 =>
    rw [eqv12] at hv12
    apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv12 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
    cases eqv11 : tv11 with
    | Tip =>
      rw [eqv11] at hv11
      apply matchTip  (mVar hv11 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv10 tv9 tv8 tv7 tv6)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.link2] <;> simp []
    | Bin tv5 tv4 tv3 tv2 tv1 =>
      rw [eqv11] at hv11
      apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv11 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
      apply ifEval (Eval_NUM_LESS _ _ _ (delta * tv5) tv10 (Eval_NUM_MULT _ _ _ delta tv5 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv5 (by rw [shortLookup]; rfl))) (mVar hv10 (by rw [shortLookup]; rfl)))
      · intro hcond1
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv9 tv8 (balanced_map.link2 (Bin tv5 tv4 tv3 tv2 tv1) tv7) tv6)) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv9 tv8 (balanced_map.link2 (Bin tv5 tv4 tv3 tv2 tv1) tv7) tv6) (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv8 (by rw [shortLookup]; rfl))) (mApp (mApp (mVar (provelink2 A B (Bin tv5 tv4 tv3 tv2 tv1) tv7) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))) (mVar hv7 (by rw [shortLookup]; rfl)))) (mVar hv6 (by rw [shortLookup]; rfl)))
        · rw [balanced_map.link2] <;> simp [hcond1]
      · intro hcond1
        apply ifEval (Eval_NUM_LESS _ _ _ (delta * tv10) tv5 (Eval_NUM_MULT _ _ _ delta tv10 (mVar (P := NUM delta) (x := delta_v) rfl (by rw [shortLookup]; rfl)) (mVar hv10 (by rw [shortLookup]; rfl))) (mVar hv5 (by rw [shortLookup]; rfl)))
        · intro hcond2
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv4 tv3 tv2 (balanced_map.link2 tv1 (Bin tv10 tv9 tv8 tv7 tv6)))) ?_ ?_
          · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv4 tv3 tv2 (balanced_map.link2 tv1 (Bin tv10 tv9 tv8 tv7 tv6))) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mVar (provelink2 A B tv1 (Bin tv10 tv9 tv8 tv7 tv6)) (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))))
          · rw [balanced_map.link2] <;> simp [hcond1,hcond2]
        · intro hcond2
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.glue (Bin tv5 tv4 tv3 tv2 tv1) (Bin tv10 tv9 tv8 tv7 tv6))) ?_ ?_
          · exact (mApp (mApp (mVar (proveglue A B (Bin tv5 tv4 tv3 tv2 tv1) (Bin tv10 tv9 tv8 tv7 tv6)) (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))))
          · rw [balanced_map.link2] <;> simp [hcond1,hcond2]
termination_by sizeOf tv11 + sizeOf tv12
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem proveinsert (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv9 : β) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (B tv9) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.insert tv6 tv7 tv9 tv8)))))) insert_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv9 hv9
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.singleton tv7 tv9)) ?_ ?_
    · exact (mApp (mApp (mVar (provesingleton A B tv7 tv9) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.insert]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv6 tv7 tv4) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv4 tv3 (balanced_map.insert tv6 tv7 tv9 tv2) tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv4 tv3 (balanced_map.insert tv6 tv7 tv9 tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (proveinsert A B tv6 tv7 tv9 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.insert] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv5 tv7 tv9 tv2 tv1)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.insert] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv4 tv3 tv2 (balanced_map.insert tv6 tv7 tv9 tv1))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv4 tv3 tv2 (balanced_map.insert tv6 tv7 tv9 tv1)) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (proveinsert A B tv6 tv7 tv9 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.insert] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem proveinsertR (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv9 : β) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (B tv9) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.insertR tv6 tv7 tv9 tv8)))))) insertr_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv9 hv9
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.singleton tv7 tv9)) ?_ ?_
    · exact (mApp (mApp (mVar (provesingleton A B tv7 tv9) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl)))
    · rw [balanced_map.insertR]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv6 tv7 tv4) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv4 tv3 (balanced_map.insertR tv6 tv7 tv9 tv2) tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv4 tv3 (balanced_map.insertR tv6 tv7 tv9 tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (proveinsertR A B tv6 tv7 tv9 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.insertR] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv5 tv4 tv3 tv2 tv1)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.insertR] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv4 tv3 tv2 (balanced_map.insertR tv6 tv7 tv9 tv1))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv4 tv3 tv2 (balanced_map.insertR tv6 tv7 tv9 tv1)) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (proveinsertR A B tv6 tv7 tv9 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv9 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.insertR] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provedelete [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.delete tv6 tv7 tv8))))) delete_1_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · rw [balanced_map.delete]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv6 tv7 tv4) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceR tv4 tv3 (balanced_map.delete tv6 tv7 tv2) tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceR A B tv4 tv3 (balanced_map.delete tv6 tv7 tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (provedelete A B tv6 tv7 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.delete] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.glue tv2 tv1)) ?_ ?_
      · exact (mApp (mApp (mVar (proveglue A B tv2 tv1) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.delete] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.balanceL tv4 tv3 tv2 (balanced_map.delete tv6 tv7 tv1))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provebalanceL A B tv4 tv3 tv2 (balanced_map.delete tv6 tv7 tv1)) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (provedelete A B tv6 tv7 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
      · rw [balanced_map.delete] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provelookup (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (BALANCED_MAP_TYPE A B tv8) (OPTION_TYPE B (balanced_map.lookup tv6 tv7 tv8))))) lookup_1_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := OPTION_TYPE B) (a := none) ?_ ?_
    · exact (buildNone (by rw [shortLookup]; rfl) )
    · rw [balanced_map.lookup]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv6 tv7 tv4) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := OPTION_TYPE B) (a := (balanced_map.lookup tv6 tv7 tv2)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provelookup A B tv6 tv7 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.lookup] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := OPTION_TYPE B) (a := (some tv3)) ?_ ?_
      · exact (buildSome (by rw [shortLookup]; rfl) (mVar hv3 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.lookup] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv6 tv7) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv7 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := OPTION_TYPE B) (a := (balanced_map.lookup tv6 tv7 tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provelookup A B tv6 tv7 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.lookup] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provefilterWithKey [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)
    (tv8 : α → β → Prop) (tv9 : Tree α β) :
    (mArrow (Arrow A (Arrow B BOOL) tv8) (mArrow (BALANCED_MAP_TYPE A B tv9) (BALANCED_MAP_TYPE A B (balanced_map.filterWithKey tv8 tv9)))) filterwithkey_v := by
  apply mRec; intro uv8 hv8
  apply mLam; intro uv9 hv9
  cases eqv9 : tv9 with
  | Tip =>
    rw [eqv9] at hv9
    apply matchTip  (mVar hv9 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · rw [balanced_map.filterWithKey]
  | Bin tv7 tv6 tv5 tv4 tv3 =>
    rw [eqv9] at hv9
    apply matchBin (P1 := NUM tv7) (P2 := A tv6) (P3 := B tv5) (P4 := BALANCED_MAP_TYPE A B tv4) (P5 := BALANCED_MAP_TYPE A B tv3) (mVar hv9 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv7 uv6 uv5 uv4 uv3 hv7 hv6 hv5 hv4 hv3
    apply mLet (P := BALANCED_MAP_TYPE A B (balanced_map.filterWithKey tv8 tv4)) (mApp (mApp (mVar (provefilterWithKey A B tv8 tv4) (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))); intro uv2 hv2
    apply mLet (P := BALANCED_MAP_TYPE A B (balanced_map.filterWithKey tv8 tv3)) (mApp (mApp (mVar (provefilterWithKey A B tv8 tv3) (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))); intro uv1 hv1
    apply ifEval (Eval_Arrow B BOOL (tv8 tv6) _ _ _ tv5 (Eval_Arrow A (Arrow B BOOL) tv8 _ _ _ tv6 (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv5 (by rw [shortLookup]; rfl)))
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv6 tv5 (balanced_map.filterWithKey tv8 tv4) (balanced_map.filterWithKey tv8 tv3))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv6 tv5 (balanced_map.filterWithKey tv8 tv4) (balanced_map.filterWithKey tv8 tv3)) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv5 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.filterWithKey] <;> simp [hcond1]
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link2 (balanced_map.filterWithKey tv8 tv4) (balanced_map.filterWithKey tv8 tv3))) ?_ ?_
      · exact (mApp (mApp (mVar (provelink2 A B (balanced_map.filterWithKey tv8 tv4) (balanced_map.filterWithKey tv8 tv3)) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · rw [balanced_map.filterWithKey] <;> simp [hcond1]
termination_by sizeOf tv9
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provetrim_help_greater (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.trim_help_greater tv6 tv7 tv8))))) trim_help_greater_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · unfold balanced_map.trim_help_greater; rw [trim] <;> simp [balanced_map.trim_help_greater]
      all_goals have oc := orderCases (tv6 tv4 tv7); grind
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    apply ifEval (Eval_Or _ _ _ True True ((tv6 tv4 tv7) = LESS) ((tv6 tv4 tv7) = EQUAL) ⟨fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv6 tv4 tv7) LESS ⟨(Eval_Arrow A ORDERING_TYPE (tv6 tv4) _ _ _ tv7 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv4 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildLess (by rw [shortLookup]; rfl) )⟩ orderEqType),fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv6 tv4 tv7) EQUAL ⟨(Eval_Arrow A ORDERING_TYPE (tv6 tv4) _ _ _ tv7 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv4 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildEqual (by rw [shortLookup]; rfl) )⟩ orderEqType)⟩ ⟨trivial,fun _ => trivial⟩)
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_greater tv6 tv7 tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provetrim_help_greater A B tv6 tv7 tv1) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.trim_help_greater; rw [trim] <;> simp
        all_goals have oc := orderCases (tv6 tv4 tv7); grind
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv5 tv4 tv3 tv2 tv1)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.trim_help_greater; rw [trim] <;> simp
        all_goals have oc := orderCases (tv6 tv4 tv7); grind
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provetrim_help_lesser (A : α → v → Prop) (B : β → v → Prop)
    (tv6 : C α) (tv7 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv6) (mArrow (A tv7) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.trim_help_lesser tv6 tv7 tv8))))) trim_help_lesser_v := by
  apply mRec; intro uv6 hv6
  apply mLam; intro uv7 hv7
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · unfold balanced_map.trim_help_lesser; rw [trim] <;> simp [balanced_map.trim_help_lesser]
      all_goals have oc := orderCases (tv6 tv4 tv7); grind
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    apply ifEval (Eval_Or _ _ _ True True ((tv6 tv4 tv7) = GREATER) ((tv6 tv4 tv7) = EQUAL) ⟨fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv6 tv4 tv7) GREATER ⟨(Eval_Arrow A ORDERING_TYPE (tv6 tv4) _ _ _ tv7 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv4 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildGreater (by rw [shortLookup]; rfl) )⟩ orderEqType),fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv6 tv4 tv7) EQUAL ⟨(Eval_Arrow A ORDERING_TYPE (tv6 tv4) _ _ _ tv7 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv6 _ _ _ tv4 (mVar hv6 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildEqual (by rw [shortLookup]; rfl) )⟩ orderEqType)⟩ ⟨trivial,fun _ => trivial⟩)
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_lesser tv6 tv7 tv2)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provetrim_help_lesser A B tv6 tv7 tv2) (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.trim_help_lesser; rw [trim] <;> simp
        all_goals have oc := orderCases (tv6 tv4 tv7); grind
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv5 tv4 tv3 tv2 tv1)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.trim_help_lesser; rw [trim] <;> simp
        all_goals have oc := orderCases (tv6 tv4 tv7); grind
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provetrim_help_middle (A : α → v → Prop) (B : β → v → Prop)
    (tv10 : C α) (tv8 : α) (tv11 : α) (tv9 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv10) (mArrow (A tv8) (mArrow (A tv11) (mArrow (BALANCED_MAP_TYPE A B tv9) (BALANCED_MAP_TYPE A B (balanced_map.trim_help_middle tv10 tv8 tv11 tv9)))))) trim_help_middle_v := by
  apply mRec; intro uv10 hv10
  apply mLam; intro uv8 hv8
  apply mLam; intro uv11 hv11
  apply mLam; intro uv9 hv9
  apply matchPair (P1 := A tv8) (P2 := BALANCED_MAP_TYPE A B tv9) (buildPair (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)))  (by apply mBound; decide)
  intro uv7 uv6 hv7 hv6
  cases eqv6 : tv9 with
  | Tip =>
    rw [eqv6] at hv6
    apply matchTip  (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · unfold balanced_map.trim_help_middle; rw [trim] <;> simp [balanced_map.trim_help_middle]
      all_goals have oc := orderCases (tv10 tv4 tv8); have oc2 := orderCases (tv10 tv4 tv11); grind
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv6] at hv6
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    apply ifEval (Eval_Or _ _ _ True True ((tv10 tv4 tv8) = LESS) ((tv10 tv4 tv8) = EQUAL) ⟨fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv10 tv4 tv8) LESS ⟨(Eval_Arrow A ORDERING_TYPE (tv10 tv4) _ _ _ tv8 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv10 _ _ _ tv4 (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildLess (by rw [shortLookup]; rfl) )⟩ orderEqType),fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv10 tv4 tv8) EQUAL ⟨(Eval_Arrow A ORDERING_TYPE (tv10 tv4) _ _ _ tv8 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv10 _ _ _ tv4 (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))),(buildEqual (by rw [shortLookup]; rfl) )⟩ orderEqType)⟩ ⟨trivial,fun _ => trivial⟩)
    · intro hcond1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_middle tv10 tv8 tv11 tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provetrim_help_middle A B tv10 tv8 tv11 tv1) (by rw [shortLookup]; rfl)) (mVar hv10 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.trim_help_middle; rw [trim] <;> simp
        all_goals have oc := orderCases (tv10 tv4 tv8); have oc2 := orderCases (tv10 tv4 tv11); grind
    · intro hcond1
      apply ifEval (Eval_Or _ _ _ True True ((tv10 tv4 tv11) = GREATER) ((tv10 tv4 tv11) = EQUAL) ⟨fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv10 tv4 tv11) GREATER ⟨(Eval_Arrow A ORDERING_TYPE (tv10 tv4) _ _ _ tv11 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv10 _ _ _ tv4 (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))),(buildGreater (by rw [shortLookup]; rfl) )⟩ orderEqType),fun _ => (Eval_Equality _ _ _ ORDERING_TYPE (tv10 tv4 tv11) EQUAL ⟨(Eval_Arrow A ORDERING_TYPE (tv10 tv4) _ _ _ tv11 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv10 _ _ _ tv4 (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))),(buildEqual (by rw [shortLookup]; rfl) )⟩ orderEqType)⟩ ⟨trivial,fun _ => trivial⟩)
      · intro hcond2
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_middle tv10 tv8 tv11 tv2)) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provetrim_help_middle A B tv10 tv8 tv11 tv2) (by rw [shortLookup]; rfl)) (mVar hv10 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))
        · unfold balanced_map.trim_help_middle; rw [trim] <;> simp
          all_goals have oc := orderCases (tv10 tv4 tv8); have oc2 := orderCases (tv10 tv4 tv11); grind
      · intro hcond2
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv5 tv4 tv3 tv2 tv1)) ?_ ?_
        · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))
        · unfold balanced_map.trim_help_middle; rw [trim] <;> simp
          all_goals have oc := orderCases (tv10 tv4 tv8); have oc2 := orderCases (tv10 tv4 tv11); grind
termination_by sizeOf tv9
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provetrim (A : α → v → Prop) (B : β → v → Prop)
    (tv4 : C α) (tv5 : Option α) (tv6 : Option α) (tv7 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv4) (mArrow (OPTION_TYPE A tv5) (mArrow (OPTION_TYPE A tv6) (mArrow (BALANCED_MAP_TYPE A B tv7) (BALANCED_MAP_TYPE A B (balanced_map.trim tv4 tv5 tv6 tv7)))))) trim_v := by
  intro _; apply closureEval; intro uv4 hv4
  apply mLam; intro uv5 hv5
  apply mLam; intro uv6 hv6
  apply mLam; intro uv7 hv7
  cases tv5 with
  | none =>
    apply matchNone  (mVar hv5 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    cases tv6 with
    | none =>
      apply matchNone  (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv7) ?_ ?_
      · exact (mVar hv7 (by rw [shortLookup]; rfl))
      · cases tv7 <;> simp [trim]
    | some tv1 =>
      apply matchSome (P1 := A tv1) (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      intro uv1 hv1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_lesser tv4 tv1 tv7)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provetrim_help_lesser A B tv4 tv1 tv7) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl)))
      · cases tv7 <;> simp [trim,trim_help_lesser]
  | some tv3 =>
    apply matchSome (P1 := A tv3) (mVar hv5 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    intro uv3 hv3
    cases tv6 with
    | none =>
      apply matchNone  (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_greater tv4 tv3 tv7)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provetrim_help_greater A B tv4 tv3 tv7) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl)))
      · cases tv7 <;> simp [trim,trim_help_greater]
    | some tv2 =>
      apply matchSome (P1 := A tv2) (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      intro uv2 hv2
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.trim_help_middle tv4 tv3 tv2 tv7)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provetrim_help_middle A B tv4 tv3 tv2 tv7) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv7 (by rw [shortLookup]; rfl)))
      · cases tv7 <;> simp [trim,trim_help_middle]

theorem provefilterLt_help (A : α → v → Prop) (B : β → v → Prop)
    (tv7 : C α) (tv6 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv7) (mArrow (A tv6) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.filterLt_help tv7 tv6 tv8))))) filterlt_help_v := by
  apply mRec; intro uv7 hv7
  apply mLam; intro uv6 hv6
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · unfold balanced_map.filterLt_help; rw [balanced_map.filterLt]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv7 tv4 tv6) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv7 tv4) _ _ _ tv6 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv4 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv4 tv3 tv2 (balanced_map.filterLt_help tv7 tv6 tv1))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv4 tv3 tv2 (balanced_map.filterLt_help tv7 tv6 tv1)) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (provefilterLt_help A B tv7 tv6 tv1) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
      · unfold balanced_map.filterLt_help; rw [balanced_map.filterLt] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv7 tv4) _ _ _ tv6 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv4 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv2) ?_ ?_
      · exact (mVar hv2 (by rw [shortLookup]; rfl))
      · unfold balanced_map.filterLt_help; rw [balanced_map.filterLt] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv7 tv4) _ _ _ tv6 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv4 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.filterLt_help tv7 tv6 tv2)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provefilterLt_help A B tv7 tv6 tv2) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.filterLt_help; rw [balanced_map.filterLt] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provefilterGt_help (A : α → v → Prop) (B : β → v → Prop)
    (tv7 : C α) (tv6 : α) (tv8 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv7) (mArrow (A tv6) (mArrow (BALANCED_MAP_TYPE A B tv8) (BALANCED_MAP_TYPE A B (balanced_map.filterGt_help tv7 tv6 tv8))))) filtergt_help_v := by
  apply mRec; intro uv7 hv7
  apply mLam; intro uv6 hv6
  apply mLam; intro uv8 hv8
  cases eqv8 : tv8 with
  | Tip =>
    rw [eqv8] at hv8
    apply matchTip  (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := Tip) ?_ ?_
    · exact (buildTip (by rw [shortLookup]; rfl) )
    · unfold balanced_map.filterGt_help; rw [balanced_map.filterGt]
  | Bin tv5 tv4 tv3 tv2 tv1 =>
    rw [eqv8] at hv8
    apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
    cases ho : (tv7 tv6 tv4) with
    | LESS =>
      apply matchLess  (mCast (P := ORDERING_TYPE) (b := LESS) (Eval_Arrow A ORDERING_TYPE (tv7 tv6) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv6 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv4 tv3 (balanced_map.filterGt_help tv7 tv6 tv2) tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv4 tv3 (balanced_map.filterGt_help tv7 tv6 tv2) tv1) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (provefilterGt_help A B tv7 tv6 tv2) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv2 (by rw [shortLookup]; rfl)))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.filterGt_help; rw [balanced_map.filterGt] <;> simp [ho]
    | EQUAL =>
      apply matchEqual  (mCast (P := ORDERING_TYPE) (b := EQUAL) (Eval_Arrow A ORDERING_TYPE (tv7 tv6) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv6 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv1) ?_ ?_
      · exact (mVar hv1 (by rw [shortLookup]; rfl))
      · unfold balanced_map.filterGt_help; rw [balanced_map.filterGt] <;> simp [ho]
    | GREATER =>
      apply matchGreater  (mCast (P := ORDERING_TYPE) (b := GREATER) (Eval_Arrow A ORDERING_TYPE (tv7 tv6) _ _ _ tv4 (Eval_Arrow A (Arrow A ORDERING_TYPE) tv7 _ _ _ tv6 (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) ho.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.filterGt_help tv7 tv6 tv1)) ?_ ?_
      · exact (mApp (mApp (mApp (mVar (provefilterGt_help A B tv7 tv6 tv1) (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
      · unfold balanced_map.filterGt_help; rw [balanced_map.filterGt] <;> simp [ho]
termination_by sizeOf tv8
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem provefilterLt (A : α → v → Prop) (B : β → v → Prop)
    (tv2 : C α) (tv3 : Option α) (tv4 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv2) (mArrow (OPTION_TYPE A tv3) (mArrow (BALANCED_MAP_TYPE A B tv4) (BALANCED_MAP_TYPE A B (balanced_map.filterLt tv2 tv3 tv4))))) filterlt_v := by
  intro _; apply closureEval; intro uv2 hv2
  apply mLam; intro uv3 hv3
  apply mLam; intro uv4 hv4
  cases tv3 with
  | none =>
    apply matchNone  (mVar hv3 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv4) ?_ ?_
    · exact (mVar hv4 (by rw [shortLookup]; rfl))
    · cases tv4 <;> simp [filterLt]
  | some tv1 =>
    apply matchSome (P1 := A tv1) (mVar hv3 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    intro uv1 hv1
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.filterLt_help tv2 tv1 tv4)) ?_ ?_
    · exact (mApp (mApp (mApp (mVar (provefilterLt_help A B tv2 tv1 tv4) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl)))
    · cases tv4 <;> simp [filterLt,filterLt_help]

theorem provefilterGt (A : α → v → Prop) (B : β → v → Prop)
    (tv2 : C α) (tv3 : Option α) (tv4 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv2) (mArrow (OPTION_TYPE A tv3) (mArrow (BALANCED_MAP_TYPE A B tv4) (BALANCED_MAP_TYPE A B (balanced_map.filterGt tv2 tv3 tv4))))) filtergt_v := by
  intro _; apply closureEval; intro uv2 hv2
  apply mLam; intro uv3 hv3
  apply mLam; intro uv4 hv4
  cases tv3 with
  | none =>
    apply matchNone  (mVar hv3 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv4) ?_ ?_
    · exact (mVar hv4 (by rw [shortLookup]; rfl))
    · cases tv4 <;> simp [filterGt]
  | some tv1 =>
    apply matchSome (P1 := A tv1) (mVar hv3 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    intro uv1 hv1
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.filterGt_help tv2 tv1 tv4)) ?_ ?_
    · exact (mApp (mApp (mApp (mVar (provefilterGt_help A B tv2 tv1 tv4) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl)))
    · cases tv4 <;> simp [filterGt,filterGt_help]

theorem provehedgeUnion (A : α → v → Prop) (B : β → v → Prop)
    (tv21 : C α) (tv22 : Option α) (tv23 : Option α) (tv24 : Tree α β) (tv25 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv21) (mArrow (OPTION_TYPE A tv22) (mArrow (OPTION_TYPE A tv23) (mArrow (BALANCED_MAP_TYPE A B tv24) (mArrow (BALANCED_MAP_TYPE A B tv25) (BALANCED_MAP_TYPE A B (balanced_map.hedgeUnion tv21 tv22 tv23 tv24 tv25))))))) hedgeunion_v := by
  apply mRec; intro uv21 hv21
  apply mLam; intro uv22 hv22
  apply mLam; intro uv23 hv23
  apply mLam; intro uv24 hv24
  apply mLam; intro uv25 hv25
  cases eqv25 : tv25 with
  | Tip =>
    rw [eqv25] at hv25
    apply matchTip  (mVar hv25 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv24) ?_ ?_
    · exact (mVar hv24 (by rw [shortLookup]; rfl))
    · unfold hedgeUnion; rw [hedge] <;> simp
  | Bin tv20 tv19 tv18 tv17 tv16 =>
    rw [eqv25] at hv25
    apply matchBin (P1 := NUM tv20) (P2 := A tv19) (P3 := B tv18) (P4 := BALANCED_MAP_TYPE A B tv17) (P5 := BALANCED_MAP_TYPE A B tv16) (mVar hv25 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv20 uv19 uv18 uv17 uv16 hv20 hv19 hv18 hv17 hv16
    cases eqv24 : tv24 with
    | Tip =>
      rw [eqv24] at hv24
      apply matchTip  (mVar hv24 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv19 tv18 (balanced_map.filterGt tv21 tv22 tv17) (balanced_map.filterLt tv21 tv23 tv16))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv19 tv18 (balanced_map.filterGt tv21 tv22 tv17) (balanced_map.filterLt tv21 tv23 tv16)) (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl))) (mVar hv18 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mVar (provefilterGt A B tv21 tv22 tv17) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv22 (by rw [shortLookup]; rfl))) (mVar hv17 (by rw [shortLookup]; rfl)))) (mApp (mApp (mApp (mVar (provefilterLt A B tv21 tv23 tv16) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv23 (by rw [shortLookup]; rfl))) (mVar hv16 (by rw [shortLookup]; rfl))))
      · unfold hedgeUnion; rw [hedge] <;> simp
    | Bin tv15 tv14 tv13 tv12 tv11 =>
      rw [eqv24] at hv24
      apply matchBin (P1 := NUM tv15) (P2 := A tv14) (P3 := B tv13) (P4 := BALANCED_MAP_TYPE A B tv12) (P5 := BALANCED_MAP_TYPE A B tv11) (mVar hv24 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv15 uv14 uv13 uv12 uv11 hv15 hv14 hv13 hv12 hv11
      cases eqv17 : tv17 with
      | Tip =>
        rw [eqv17] at hv17
        apply matchTip  (mVar hv17 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
        cases eqv16 : tv16 with
        | Tip =>
          rw [eqv16] at hv16
          apply matchTip  (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.insertR tv21 tv19 tv18 (Bin tv15 tv14 tv13 tv12 tv11))) ?_ ?_
          · exact (mApp (mApp (mApp (mApp (mVar (proveinsertR A B tv21 tv19 tv18 (Bin tv15 tv14 tv13 tv12 tv11)) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv19 (by rw [shortLookup]; rfl))) (mVar hv18 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv15 (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl)) (mVar hv13 (by rw [shortLookup]; rfl)) (mVar hv12 (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))))
          · unfold hedgeUnion; rw [hedge] <;> simp
        | Bin tv5 tv4 tv3 tv2 tv1 =>
          rw [eqv16] at hv16
          apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv16 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
          intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
          refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv14 tv13 (balanced_map.hedgeUnion tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1)))) (balanced_map.hedgeUnion tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1)))))) ?_ ?_
          · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv14 tv13 (balanced_map.hedgeUnion tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1)))) (balanced_map.hedgeUnion tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1))))) (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl))) (mVar hv13 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mApp (mVar (provehedgeUnion A B tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1)))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv22 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv12 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provetrim A B tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv22 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))))))) (mApp (mApp (mApp (mApp (mApp (mVar (provehedgeUnion A B tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1)))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv23 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provetrim A B tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 Tip (Bin tv5 tv4 tv3 tv2 tv1))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv23 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildTip (by rw [shortLookup]; rfl) ) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl)))))))
          · unfold hedgeUnion; rw [hedge] <;> simp
      | Bin tv10 tv9 tv8 tv7 tv6 =>
        rw [eqv17] at hv17
        apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv17 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
        intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
        refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.link tv14 tv13 (balanced_map.hedgeUnion tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16))) (balanced_map.hedgeUnion tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16))))) ?_ ?_
        · exact (mApp (mApp (mApp (mApp (mVar (provelink A B tv14 tv13 (balanced_map.hedgeUnion tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16))) (balanced_map.hedgeUnion tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16)))) (by rw [shortLookup]; rfl)) (mVar hv14 (by rw [shortLookup]; rfl))) (mVar hv13 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mApp (mVar (provehedgeUnion A B tv21 tv22 (some tv14) tv12 (balanced_map.trim tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv22 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv12 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provetrim A B tv21 tv22 (some tv14) (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16)) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (mVar hv22 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv16 (by rw [shortLookup]; rfl)))))) (mApp (mApp (mApp (mApp (mApp (mVar (provehedgeUnion A B tv21 (some tv14) tv23 tv11 (balanced_map.trim tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16))) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv23 (by rw [shortLookup]; rfl))) (mVar hv11 (by rw [shortLookup]; rfl))) (mApp (mApp (mApp (mApp (mVar (provetrim A B tv21 (some tv14) tv23 (Bin tv20 tv19 tv18 (Bin tv10 tv9 tv8 tv7 tv6) tv16)) (by rw [shortLookup]; rfl)) (mVar hv21 (by rw [shortLookup]; rfl))) (buildSome (by rw [shortLookup]; rfl) (mVar hv14 (by rw [shortLookup]; rfl)))) (mVar hv23 (by rw [shortLookup]; rfl))) (buildBin (by rw [shortLookup]; rfl) (mVar hv20 (by rw [shortLookup]; rfl)) (mVar hv19 (by rw [shortLookup]; rfl)) (mVar hv18 (by rw [shortLookup]; rfl)) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl))) (mVar hv16 (by rw [shortLookup]; rfl))))))
        · unfold hedgeUnion; rw [hedge] <;> simp
termination_by sizeOf tv24
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem proveunion (A : α → v → Prop) (B : β → v → Prop)
    (tv11 : C α) (tv12 : Tree α β) (tv13 : Tree α β) :
    (mArrow (Arrow A (Arrow A ORDERING_TYPE) tv11) (mArrow (BALANCED_MAP_TYPE A B tv12) (mArrow (BALANCED_MAP_TYPE A B tv13) (BALANCED_MAP_TYPE A B (balanced_map.union tv11 tv12 tv13))))) union_v := by
  intro _; apply closureEval; intro uv11 hv11
  apply mLam; intro uv12 hv12
  apply mLam; intro uv13 hv13
  cases tv12 with
  | Tip =>
    apply matchTip  (mVar hv12 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
    refine mCast (P := BALANCED_MAP_TYPE A B) (a := tv13) ?_ ?_
    · exact (mVar hv13 (by rw [shortLookup]; rfl))
    · simp [balanced_map.union]
  | Bin tv10 tv9 tv8 tv7 tv6 =>
    apply matchBin (P1 := NUM tv10) (P2 := A tv9) (P3 := B tv8) (P4 := BALANCED_MAP_TYPE A B tv7) (P5 := BALANCED_MAP_TYPE A B tv6) (mVar hv12 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
    intro uv10 uv9 uv8 uv7 uv6 hv10 hv9 hv8 hv7 hv6
    cases tv13 with
    | Tip =>
      apply matchTip  (mVar hv13 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (Bin tv10 tv9 tv8 tv7 tv6)) ?_ ?_
      · exact (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))
      · simp [balanced_map.union,hedgeUnion,hedge]
    | Bin tv5 tv4 tv3 tv2 tv1 =>
      apply matchBin (P1 := NUM tv5) (P2 := A tv4) (P3 := B tv3) (P4 := BALANCED_MAP_TYPE A B tv2) (P5 := BALANCED_MAP_TYPE A B tv1) (mVar hv13 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl) (by apply mBound; decide)
      intro uv5 uv4 uv3 uv2 uv1 hv5 hv4 hv3 hv2 hv1
      refine mCast (P := BALANCED_MAP_TYPE A B) (a := (balanced_map.hedgeUnion tv11 none none (Bin tv10 tv9 tv8 tv7 tv6) (Bin tv5 tv4 tv3 tv2 tv1))) ?_ ?_
      · exact (mApp (mApp (mApp (mApp (mApp (mVar (provehedgeUnion A B tv11 none none (Bin tv10 tv9 tv8 tv7 tv6) (Bin tv5 tv4 tv3 tv2 tv1)) (by rw [shortLookup]; rfl)) (mVar hv11 (by rw [shortLookup]; rfl))) (buildNone (by rw [shortLookup]; rfl) )) (buildNone (by rw [shortLookup]; rfl) )) (buildBin (by rw [shortLookup]; rfl) (mVar hv10 (by rw [shortLookup]; rfl)) (mVar hv9 (by rw [shortLookup]; rfl)) (mVar hv8 (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl)) (mVar hv6 (by rw [shortLookup]; rfl)))) (buildBin (by rw [shortLookup]; rfl) (mVar hv5 (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl)) (mVar hv3 (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl)) (mVar hv1 (by rw [shortLookup]; rfl))))
      · simp [balanced_map.union,hedgeUnion,hedge]

theorem provemlmap_lookup (A : α → v → Prop) (B : β → v → Prop)  :
    (Arrow (MAP_TYPE A B) (Arrow (A) (OPTION_TYPE B))) mlmap.lookup lookup_1_v_0 := by
  intro tv4; apply closureEval; intro uv4 hv4
  apply Eval_Fun; intro uv3 tv3 hv3
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv4.cmp) (P2 := BALANCED_MAP_TYPE A B tv4.tree) (mVar hv4 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv2 uv1 hv2 hv1
  refine mCast (P := OPTION_TYPE B) (a := (balanced_map.lookup tv4.cmp tv3 tv4.tree)) ?_ ?_
  · exact (mApp (mApp (mApp (mVar (provelookup A B tv4.cmp tv3 tv4.tree) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl)))
  · rfl

theorem provemlmap_delete [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop)  :
    (Arrow (MAP_TYPE A B) (Arrow (A) (MAP_TYPE A B))) mlmap.delete delete_1_v_0 := by
  intro tv4; apply closureEval; intro uv4 hv4
  apply Eval_Fun; intro uv3 tv3 hv3
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv4.cmp) (P2 := BALANCED_MAP_TYPE A B tv4.tree) (mVar hv4 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv2 uv1 hv2 hv1
  refine mCast (P := MAP_TYPE A B) (a := (mlmap.Map tv4.cmp (balanced_map.delete tv4.cmp tv3 tv4.tree))) ?_ ?_
  · exact (buildMap (by rw [shortLookup]; rfl) (mVar hv2 (by rw [shortLookup]; rfl)) (mApp (mApp (mApp (mVar (provedelete A B tv4.cmp tv3 tv4.tree) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
  · rfl

theorem provemlmap_insert (A : α → v → Prop) (B : β → v → Prop)  :
    (Arrow (MAP_TYPE A B) (Arrow (A) (Arrow (B) (MAP_TYPE A B)))) mlmap.insert insert_1_v := by
  intro tv5; apply closureEval; intro uv5 hv5
  apply Eval_Fun; intro uv3 tv3 hv3
  apply Eval_Fun; intro uv4 tv4 hv4
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv5.cmp) (P2 := BALANCED_MAP_TYPE A B tv5.tree) (mVar hv5 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv2 uv1 hv2 hv1
  refine mCast (P := MAP_TYPE A B) (a := (mlmap.Map tv5.cmp (balanced_map.insert tv5.cmp tv3 tv4 tv5.tree))) ?_ ?_
  · exact (buildMap (by rw [shortLookup]; rfl) (mVar hv2 (by rw [shortLookup]; rfl)) (mApp (mApp (mApp (mApp (mVar (proveinsert A B tv5.cmp tv3 tv4 tv5.tree) (by rw [shortLookup]; rfl)) (mVar hv2 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
  · rfl

theorem provemlmap_union (A : α → v → Prop) (B : β → v → Prop)  :
    (Arrow (MAP_TYPE A B) (Arrow (MAP_TYPE A B) (MAP_TYPE A B))) mlmap.union union_1_v := by
  intro tv6; apply closureEval; intro uv6 hv6
  apply Eval_Fun; intro uv5 tv5 hv5
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv6.cmp) (P2 := BALANCED_MAP_TYPE A B tv6.tree) (mVar hv6 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv4 uv3 hv4 hv3
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv5.cmp) (P2 := BALANCED_MAP_TYPE A B tv5.tree) (mVar hv5 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv2 uv1 hv2 hv1
  refine mCast (P := MAP_TYPE A B) (a := (mlmap.Map tv6.cmp (balanced_map.union tv6.cmp tv6.tree tv5.tree))) ?_ ?_
  · exact (buildMap (by rw [shortLookup]; rfl) (mVar hv4 (by rw [shortLookup]; rfl)) (mApp (mApp (mApp (mVar (proveunion A B tv6.cmp tv6.tree tv5.tree) (by rw [shortLookup]; rfl)) (mVar hv4 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv1 (by rw [shortLookup]; rfl))))
  · rfl

theorem provemlmap_diff [Nonempty α] [Nonempty β] (A : α → v → Prop) (B : β → v → Prop) (G : γ → v → Prop)  :
    (Arrow (MAP_TYPE A B) (Arrow (MAP_TYPE A G) (MAP_TYPE A B))) mlmap.diff diff_v := by
  intro tv9; apply closureEval; intro uv9 hv9
  apply Eval_Fun; intro uv8 tv8 hv8
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv9.cmp) (P2 := BALANCED_MAP_TYPE A B tv9.tree) (mVar hv9 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv7 uv6 hv7 hv6
  apply matchMap (P1 := Arrow A (Arrow A ORDERING_TYPE) tv8.cmp) (P2 := BALANCED_MAP_TYPE A G tv8.tree) (mVar hv8 (by rw [shortLookup]; rfl)) (by rw [shortLookup]; rfl) (by apply mBound; decide)
  intro uv5 uv4 hv5 hv4
  refine mCast (P := MAP_TYPE A B) (a := (mlmap.Map tv9.cmp (balanced_map.filterWithKey (fun key _ => balanced_map.lookup tv9.cmp key tv8.tree = none) tv9.tree))) ?_ ?_
  · exact (buildMap (by rw [shortLookup]; rfl) (mVar hv7 (by rw [shortLookup]; rfl)) (mApp (mApp (mVar (provefilterWithKey A B (fun key _ => balanced_map.lookup tv9.cmp key tv8.tree = none) tv9.tree) (by rw [shortLookup]; rfl)) (by
        apply Eval_Fun; intro uv3 tv3 hv3
        apply Eval_Fun; intro uv2 tv2 hv2
        have step := provelookup A G tv9.cmp tv3 tv8.tree
        cases hh : balanced_map.lookup tv9.cmp tv3 tv8.tree with
        | none =>
          apply matchNone (mCast (P := OPTION_TYPE G) (b := none) (mApp (mApp (mApp (mVar step (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) hh.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          simp only [hh]; exact mCast (P := BOOL) (Eval_NUM_LESS_EQ _ _ _ 0 0 (Eval_Val_NUM _ 0) (Eval_Val_NUM _ 0)) (by simp)
        | some v =>
          apply matchSome (P1 := G v) (mCast (P := OPTION_TYPE G) (b := some v) (mApp (mApp (mApp (mVar step (by rw [shortLookup]; rfl)) (mVar hv7 (by rw [shortLookup]; rfl))) (mVar hv3 (by rw [shortLookup]; rfl))) (mVar hv4 (by rw [shortLookup]; rfl))) hh.symm) (by rw [shortLookup]; rfl) (by rw [shortLookup]; rfl)
          intro u1 h1; simp only [hh]; exact mCast (P := BOOL) (Eval_NUM_LESS _ _ _ 0 0 (Eval_Val_NUM _ 0) (Eval_Val_NUM _ 0)) (by simp))) (mVar hv6 (by rw [shortLookup]; rfl))))
  · rfl

end Aux.M6PartB

namespace MapProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ArrayProg balanced_map std_prelude CharProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (MAP_TYPE b a --> b --> OPTION_TYPE a) lookup lookup_1_v_0 ∧
  (MAP_TYPE a b --> MAP_TYPE a c --> MAP_TYPE a b) diff diff_v ∧
  (MAP_TYPE a b --> MAP_TYPE a b --> MAP_TYPE a b) union union_1_v ∧
  (MAP_TYPE a b --> a --> MAP_TYPE a b) delete delete_1_v_0 ∧
  (MAP_TYPE a b --> a --> b --> MAP_TYPE a b) insert insert_1_v -/
theorem mlmap_op_v_thms [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (MAP_TYPE b a) (Arrow b (OPTION_TYPE a)) mlmap.lookup lookup_1_v_0 ∧
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a c) (MAP_TYPE a b)) mlmap.diff diff_v ∧
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b)) mlmap.union union_1_v ∧
    Arrow (MAP_TYPE a b) (Arrow a (MAP_TYPE a b)) mlmap.delete delete_1_v_0 ∧
    Arrow (MAP_TYPE a b) (Arrow a (Arrow b (MAP_TYPE a b))) mlmap.insert insert_1_v := by
  exact ⟨Aux.M6PartB.provemlmap_lookup b a, Aux.M6PartB.provemlmap_diff a b c,
    Aux.M6PartB.provemlmap_union a b, Aux.M6PartB.provemlmap_delete a b,
    Aux.M6PartB.provemlmap_insert a b⟩

end MapProg
