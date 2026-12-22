-- Translation of CakeML `translator/other-examples/example_parser_genScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Aux.M7PartB.Lists
import CakeML.Aux.M6PartD.Calls
import CakeML.Translator.OtherExamples.Auxiliary.SlrParserGen

noncomputable section
open Classical
namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: (∀s. SLR_PARSER_GEN_SYMBOL_v (TS s) = Conv (SOME (TypeStamp «Ts» 6 0)) [LIST_v CHAR_v s]) ∧
  ∀s. SLR_PARSER_GEN_SYMBOL_v (NTS s) = Conv (SOME (TypeStamp «Nts» 6 1)) [LIST_v CHAR_v s] -/
def SLR_PARSER_GEN_SYMBOL_v : symbol → v
  | .TS s => Conv (some (TypeStamp (mlit "Ts") 6 0)) [LIST_v CHAR_v s]
  | .NTS s => Conv (some (TypeStamp (mlit "Nts") 6 1)) [LIST_v CHAR_v s]
/- HOL4: (∀x_1_x1_1_ v.
     SLR_PARSER_GEN_SYMBOL_TYPE (TS x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Ts» 6 0)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    SLR_PARSER_GEN_SYMBOL_TYPE (NTS x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Nts» 6 1)) [v1_1] ∧ LIST_TYPE CHAR x_2_x2_1_ v1_1 -/
def SLR_PARSER_GEN_SYMBOL_TYPE : symbol → v → Prop
  | .TS x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Ts") 6 0)) [v2_1])) ∧ (LIST_TYPE CHAR x_1_x1_1_ v2_1)
  | .NTS x_2_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Nts") 6 1)) [v1_1])) ∧ (LIST_TYPE CHAR x_2_x2_1_ v1_1)
/- HOL4: ∀s l.
    SLR_PARSER_GEN_RULE_v (rule s l) =
    Conv (SOME (TypeStamp «Rule» 7 0)) [LIST_v CHAR_v s; LIST_v SLR_PARSER_GEN_SYMBOL_v l] -/
def SLR_PARSER_GEN_RULE_v : rule → v
  | .rule s l => Conv (some (TypeStamp (mlit "Rule") 7 0)) [LIST_v CHAR_v s, LIST_v SLR_PARSER_GEN_SYMBOL_v l]
/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    SLR_PARSER_GEN_RULE_TYPE (rule x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Rule» 7 0)) [v1_1; v1_2] ∧ LIST_TYPE CHAR x_2_x1_1_ v1_1 ∧
      LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE x_1_x1_2_ v1_2 -/
def SLR_PARSER_GEN_RULE_TYPE : rule → v → Prop
  | .rule x_2_x1_1_ x_1_x1_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Rule") 7 0)) [v1_1, v1_2])) ∧ ((LIST_TYPE CHAR x_2_x1_1_ v1_1) ∧ (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE x_1_x1_2_ v1_2))
mutual
/- HOL4: (∀s. SLR_PARSER_GEN_PTREE_v (Leaf s) = Conv (SOME (TypeStamp «Leaf» 8 0)) [LIST_v CHAR_v s]) ∧
  (∀s l.
     SLR_PARSER_GEN_PTREE_v (Node s l) =
     Conv (SOME (TypeStamp «Node» 8 1)) [LIST_v CHAR_v s; SLR_PARSER_GEN_PTREE_v_aux_1 l]) ∧
  SLR_PARSER_GEN_PTREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    SLR_PARSER_GEN_PTREE_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [SLR_PARSER_GEN_PTREE_v h; SLR_PARSER_GEN_PTREE_v_aux_1 t] -/
def SLR_PARSER_GEN_PTREE_v : ptree → v
  | .Leaf s => Conv (some (TypeStamp (mlit "Leaf") 8 0)) [LIST_v CHAR_v s]
  | .Node s l => Conv (some (TypeStamp (mlit "Node") 8 1)) [LIST_v CHAR_v s, SLR_PARSER_GEN_PTREE_v_aux_1 l]
/- HOL4: SLR_PARSER_GEN_PTREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    SLR_PARSER_GEN_PTREE_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [SLR_PARSER_GEN_PTREE_v h; SLR_PARSER_GEN_PTREE_v_aux_1 t] -/
def SLR_PARSER_GEN_PTREE_v_aux_1 : List ptree → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [SLR_PARSER_GEN_PTREE_v h, SLR_PARSER_GEN_PTREE_v_aux_1 t]
end
mutual
/- HOL4: (∀x_1_x1_1_ v.
     SLR_PARSER_GEN_PTREE_TYPE (Leaf x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Leaf» 8 0)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    SLR_PARSER_GEN_PTREE_TYPE (Node x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Node» 8 1)) [v1_1; v1_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v1_1 ∧
      LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE x_2_x2_2_ v1_2 -/
def SLR_PARSER_GEN_PTREE_TYPE : ptree → v → Prop
  | .Leaf x, v => ∃ v2_1, v = Conv (some (TypeStamp (mlit "Leaf") 8 0)) [v2_1] ∧ LIST_TYPE CHAR x v2_1
  | .Node x y, v => ∃ v1_1 v1_2, v = Conv (some (TypeStamp (mlit "Node") 8 1)) [v1_1, v1_2] ∧
      LIST_TYPE CHAR x v1_1 ∧ Aux.SLR_PARSER_GEN_PTREE_TYPE_list y v1_2
/- HOL4: LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE (the instance used above) -/
def Aux.SLR_PARSER_GEN_PTREE_TYPE_list : List ptree → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ SLR_PARSER_GEN_PTREE_TYPE x y ∧
      Aux.SLR_PARSER_GEN_PTREE_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end
/- HOL4: ∀s p.
    SLR_PARSER_GEN_ITEM_v (item s p) =
    Conv (SOME (TypeStamp «Item» 9 0))
      [LIST_v CHAR_v s; PAIR_v (LIST_v SLR_PARSER_GEN_SYMBOL_v) (LIST_v SLR_PARSER_GEN_SYMBOL_v) p] -/
def SLR_PARSER_GEN_ITEM_v : item → v
  | .item s p => Conv (some (TypeStamp (mlit "Item") 9 0)) [LIST_v CHAR_v s, PAIR_v (LIST_v SLR_PARSER_GEN_SYMBOL_v) (LIST_v SLR_PARSER_GEN_SYMBOL_v) p]
/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    SLR_PARSER_GEN_ITEM_TYPE (item x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Item» 9 0)) [v1_1; v1_2] ∧ LIST_TYPE CHAR x_2_x1_1_ v1_1 ∧
      PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) x_1_x1_2_ v1_2 -/
def SLR_PARSER_GEN_ITEM_TYPE : item → v → Prop
  | .item x_2_x1_1_ x_1_x1_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Item") 9 0)) [v1_1, v1_2])) ∧ ((LIST_TYPE CHAR x_2_x1_1_ v1_1) ∧ (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) x_1_x1_2_ v1_2))
/- HOL4: (∀r. SLR_PARSER_GEN_ACTION_v (REDUCE r) = Conv (SOME (TypeStamp «Reduce» 10 0)) [SLR_PARSER_GEN_RULE_v r]) ∧
  (∀l. SLR_PARSER_GEN_ACTION_v (GOTO l) = Conv (SOME (TypeStamp «Goto» 10 1)) [LIST_v SLR_PARSER_GEN_ITEM_v l]) ∧
  SLR_PARSER_GEN_ACTION_v NA = Conv (SOME (TypeStamp «Na» 10 2)) [] -/
def SLR_PARSER_GEN_ACTION_v : action → v
  | .REDUCE r => Conv (some (TypeStamp (mlit "Reduce") 10 0)) [SLR_PARSER_GEN_RULE_v r]
  | .GOTO l => Conv (some (TypeStamp (mlit "Goto") 10 1)) [LIST_v SLR_PARSER_GEN_ITEM_v l]
  | .NA => Conv (some (TypeStamp (mlit "Na") 10 2)) []
/- HOL4: (∀x_1_x1_1_ v.
     SLR_PARSER_GEN_ACTION_TYPE (REDUCE x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Reduce» 10 0)) [v3_1] ∧ SLR_PARSER_GEN_RULE_TYPE x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     SLR_PARSER_GEN_ACTION_TYPE (GOTO x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Goto» 10 1)) [v2_1] ∧ LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE x_2_x2_1_ v2_1) ∧
  ∀v. SLR_PARSER_GEN_ACTION_TYPE NA v ⇔ v = Conv (SOME (TypeStamp «Na» 10 2)) [] -/
def SLR_PARSER_GEN_ACTION_TYPE : action → v → Prop
  | .REDUCE x_1_x1_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Reduce") 10 0)) [v3_1])) ∧ (SLR_PARSER_GEN_RULE_TYPE x_1_x1_1_ v3_1)
  | .GOTO x_2_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Goto") 10 1)) [v2_1])) ∧ (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE x_2_x2_1_ v2_1)
  | .NA, v => v = (Conv (some (TypeStamp (mlit "Na") 10 2)) [])

/- HOL4: ∀a0 a1.
    take1_side a0 a1 ⇔
    (∀x3_n_.
       a0 = SUC x3_n_ ⇒
       ∀x2_v4_ x1_v3_.
         (a1 = [] ⇒ F) ∧
         (a1 = x2_v4_::x1_v3_ ⇒ 1 ≤ SUC x3_n_ ∧ (¬F ⇒ ((T ∧ T) ∧ 1 ≤ SUC x3_n_) ∧ take1_side (SUC x3_n_ − 1) x1_v3_))) ∧
    (a0 = 0 ∧ a1 = [] ∨ (∃x5_v5_ x4_v4_. a0 = 0 ∧ a1 = x4_v4_::x5_v5_) ∨
     ∃x8_v7_ x7_v6_ x6_v3_. a0 = SUC x6_v3_ ∧ a1 = x7_v6_::x8_v7_) -/
def take1_side : Nat → List α → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | n + 1, _ :: xs => True ∧ take1_side n xs
/- HOL4: ∀v2 v1. take_1_side v2 v1 ⇔ LENGTH v1 ≥ v2 ⇒ take1_side v2 v1 -/
def take_1_side (v2 : Nat) (v1 : List α) : Prop :=
  ((LENGTH v1) ≥ v2) → (take1_side v2 v1)
/- HOL4: ∀v. the_side v ⇔ v ≠ NONE ∧ ∃x. v = SOME x -/
def the_side (v : Option α) : Prop := v ≠ none ∧ ∃ x, v = some x
/- HOL4: ∀v2 v3.
    buildtree_side v2 v3 ⇔
    (take (LENGTH v3) (MAP (ptree2Sym ∘ SND) v2) ≠ NONE ⇒
     the_side (take (LENGTH v3) (MAP (ptree2Sym ∘ SND) v2)) ∧
     (v3 = THE (take (LENGTH v3) (MAP (ptree2Sym ∘ SND) v2)) ⇒ take_1_side (LENGTH v3) (MAP SND v2))) ∧
    take_1_side (LENGTH v3) (MAP (ptree2Sym ∘ SND) v2) -/
def buildtree_side (v2 : List (α × ptree)) (v3 : List symbol) : Prop :=
  (take (LENGTH v3) (List.map (ptree2Sym ∘ Prod.snd) v2) ≠ none →
    the_side (take (LENGTH v3) (List.map (ptree2Sym ∘ Prod.snd) v2)) ∧
    (v3 = THE (take (LENGTH v3) (List.map (ptree2Sym ∘ Prod.snd) v2)) →
      take_1_side (LENGTH v3) (List.map Prod.snd v2))) ∧
  take_1_side (LENGTH v3) (List.map (ptree2Sym ∘ Prod.snd) v2)
/- HOL4: ∀v4 v5.
    addrule_side v4 v5 ⇔
    ∀v3 v2.
      v5 = rule v3 v2 ⇒
      (buildTree v4 (REVERSE v2) ≠ NONE ⇒ the_side (buildTree v4 (REVERSE v2))) ∧ buildtree_side v4 (REVERSE v2) -/
def addrule_side (v4 : List (α × ptree)) (v5 : rule) : Prop :=
  ∀ v3 v2, v5 = rule.rule v3 v2 →
    (buildTree v4 (REVERSE v2) ≠ none → the_side (buildTree v4 (REVERSE v2))) ∧ buildtree_side v4 (REVERSE v2)
/- HOL4: ∀v20 v v21.
    doreduce_side v20 v v21 ⇔
    (∃ $rem itl s os rst sym. v = (sym::rst,os,(s,itl):: $rem)) ∧
    ∀v19 v18.
      v = (v19,v18) ⇒
      ∀v17 v16.
        v19 ≠ [] ∧
        (v19 = v17::v16 ⇒
         ∀v15 v14.
           v18 = (v15,v14) ⇒
           ∀v13 v12. v14 ≠ [] ∧ (v14 = v13::v12 ⇒ ∀v11 v10. v13 = (v11,v10) ∧ ¬isNonTmnlSym v17 ⇒ addrule_side v15 v21)) -/
def doreduce_side (_v20 : (List α → symbol → List α) × β)
    (v : List symbol × List ((symbol × List α) × ptree) × List (symbol × List α)) (v21 : rule) : Prop :=
  (∃ rem itl s os rst sym, v = (sym :: rst, os, (s, itl) :: rem)) ∧
  ∀ v19 v18, v = (v19, v18) →
    ∀ v17 v16, v19 ≠ [] ∧ (v19 = v17 :: v16 →
      ∀ v15 v14, v18 = (v15, v14) →
        ∀ v13 v12, v14 ≠ [] ∧ (v14 = v13 :: v12 →
          ∀ v11 v10, v13 = (v11, v10) ∧ ¬ isNonTmnlSym v17 → addrule_side v15 v21))
/- HOL4: ∀v20 v.
    parse_side v20 v ⇔
    (∃ $rem itl s os inp. v = (inp,os,(s,itl):: $rem)) ∧
    ∀v19 v18.
      v = (v19,v18) ⇒
      ∀v17 v16.
        v18 = (v17,v16) ⇒
        ∀v15 v14.
          v16 ≠ [] ∧
          (v16 = v15::v14 ⇒
           ∀v13 v12.
             v15 = (v13,v12) ⇒
             ∀v11.
               v20 = SOME v11 ⇒
               ∀v10 v9.
                 v19 = v10::v9 ⇒
                 ∀v8 v7.
                   (v9 = [] ⇒ ∀v1. getState v11 v12 v10 = REDUCE v1 ⇒ doreduce_side v11 ([v10],v17,(v13,v12)::v14) v1) ∧
                   (v9 = v8::v7 ⇒
                    ∀v4. getState v11 v12 v10 = REDUCE v4 ⇒ doreduce_side v11 (v10::v8::v7,v17,(v13,v12)::v14) v4)) -/
def parse_side (v20 : Option ((List item → symbol → List item) × (List item → HOL.string → List rule)))
    (v : List symbol × List ((symbol × state) × ptree) × List (symbol × state)) : Prop :=
  (∃ rem itl s os inp, v = (inp, os, (s, itl) :: rem)) ∧
  ∀ v19 v18, v = (v19, v18) →
    ∀ v17 v16, v18 = (v17, v16) →
      ∀ v15 v14, v16 ≠ [] ∧ (v16 = v15 :: v14 →
        ∀ v13 v12, v15 = (v13, v12) →
          ∀ v11, v20 = some v11 →
            ∀ v10 v9, v19 = v10 :: v9 →
              ∀ v8 v7,
                (v9 = [] → ∀ v1, getState v11 v12 v10 = REDUCE v1 →
                  doreduce_side v11 ([v10], v17, (v13, v12) :: v14) v1) ∧
                (v9 = v8 :: v7 → ∀ v4, getState v11 v12 v10 = REDUCE v4 →
                  doreduce_side v11 (v10 :: v8 :: v7, v17, (v13, v12) :: v14) v4))
/- HOL4: ∀v28 v26 v27.
    parser_side v28 v26 v27 ⇔
    ∀v25 v24.
      v28 = (v25,v24) ⇒
      ∀v23 v22.
        v24 = (v23,v22) ⇒
        IS_SOME
          (OWHILE (λv15. case v15 of NONE => F | SOME v14 => ¬exitCond (v23,NTS v22) v14)
             (λv21. case v21 of NONE => NONE | SOME (v19,v17,v16) => parse v26 (v19,v17,v16)) (SOME (init v25 v27))) ∧
        ∀v19 v17 v16. parse_side v26 (v19,v17,v16) -/
def parser_side (v28 : (symbol × state) × HOL.string × HOL.string)
    (v26 : Option ((List item → symbol → List item) × (List item → HOL.string → List rule)))
    (v27 : List symbol) : Prop :=
  ∀ v25 v24, v28 = (v25, v24) →
    ∀ v23 v22, v24 = (v23, v22) →
      IS_SOME (OWHILE
        (fun v15 : Option (List symbol × List ((symbol × state) × ptree) × List (symbol × state)) =>
          match v15 with | none => False | some v14 => ¬ exitCond (v23, NTS v22) v14)
        (fun v21 => match v21 with | none => none | some (v19, v17, v16) => parse v26 (v19, v17, v16))
        (some (init v25 v27))) ∧
      ∀ v19 v17 v16, parse_side v26 (v19, v17, v16)
/- HOL4: push_v =
  Closure (merge_env ListProg_env_81 init_env) «v2»
    (Fun «v1» (Con (SOME (Short «::»)) [Var (Short «v1»); Var (Short «v2»)])) -/
def push_v : v :=
  Closure (merge_env ListProg_env_81 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: example_parser_gen_env = write «push» push_v ListProg_env_81 -/
def example_parser_gen_env : sem_env v :=
  write (mlit "push") push_v ListProg_env_81
/- HOL4: pop_v =
  Recclosure (merge_env example_parser_gen_env init_env)
    [(«pop»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp
                  [App Opapp [Var (Short «pop»); Var (Short «v1»)];
                   App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]))]))] «pop» -/
def pop_v : v :=
  Recclosure (merge_env example_parser_gen_env init_env) [((mlit "pop"), (mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pop")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]))]))] (mlit "pop")
/- HOL4: example_parser_gen_env_0 = write «pop» pop_v example_parser_gen_env -/
def example_parser_gen_env_0 : sem_env v :=
  write (mlit "pop") pop_v example_parser_gen_env
/- HOL4: take1_v =
  Recclosure (merge_env example_parser_gen_env_0 init_env)
    [(«take1»,«v0»,
      Fun «v»
        (If (App (Test Equal IntT) [Var (Short «v0»); Lit (IntLit 0)])
           (Mat (Var (Short «v»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «[]»)) [])])
           (Mat (Var (Short «v»))
              [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                If (App (Test Equal IntT) [Var (Short «v0»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [Var (Short «v4»);
                      App Opapp
                        [App Opapp [Var (Short «take1»); App (Arith Sub IntT) [Var (Short «v0»); Lit (IntLit 1)]];
                         Var (Short «v3»)]]))])))] «take1» -/
def take1_v : v :=
  Recclosure (merge_env example_parser_gen_env_0 init_env) [((mlit "take1"), (mlit "v0"), ast.Fun (mlit "v") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v0")), ast.Lit (ast.IntLit 0)]) (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "[]"))) [])]) (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v0")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "take1")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v0")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v3"))]]))])))] (mlit "take1")
/- HOL4: example_parser_gen_env_1 = write «take1» take1_v example_parser_gen_env_0 -/
def example_parser_gen_env_1 : sem_env v :=
  write (mlit "take1") take1_v example_parser_gen_env_0
/- HOL4: take_1_v =
  Closure (merge_env example_parser_gen_env_1 init_env) «v2»
    (Fun «v1»
       (If
          (App (Test (Compare Geq) IntT)
             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Var (Short «v2»)])
          (Con (SOME (Short «Some»)) [App Opapp [App Opapp [Var (Short «take1»); Var (Short «v2»)]; Var (Short «v1»)]])
          (Con (SOME (Short «None»)) []))) -/
def take_1_v : v :=
  Closure (merge_env example_parser_gen_env_1 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) ast.IntT) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Some"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "take1")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]]) (ast.Con (some (Short (mlit "None"))) [])))
/- HOL4: example_parser_gen_env_2 = write «take_1» take_1_v example_parser_gen_env_1 -/
def example_parser_gen_env_2 : sem_env v :=
  write (mlit "take_1") take_1_v example_parser_gen_env_1
/- HOL4: example_parser_gen_env_3 =
  write_cons «Nts» (1,TypeStamp «Nts» 6 1) (write_cons «Ts» (1,TypeStamp «Ts» 6 0) example_parser_gen_env_2) -/
def example_parser_gen_env_3 : sem_env v :=
  write_cons (mlit "Nts") (1, TypeStamp (mlit "Nts") 6 1) (write_cons (mlit "Ts") (1, TypeStamp (mlit "Ts") 6 0) example_parser_gen_env_2)
/- HOL4: isnontmnlsym_v =
  Closure (merge_env example_parser_gen_env_3 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ts»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Nts»)) [Pvar «v2»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def isnontmnlsym_v : v :=
  Closure (merge_env example_parser_gen_env_3 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ts"))) [ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Nts"))) [ast.Pvar (mlit "v2")], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: example_parser_gen_env_4 = write «isnontmnlsym» isnontmnlsym_v example_parser_gen_env_3 -/
def example_parser_gen_env_4 : sem_env v :=
  write (mlit "isnontmnlsym") isnontmnlsym_v example_parser_gen_env_3
/- HOL4: sym2str_v =
  Closure (merge_env example_parser_gen_env_4 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ts»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Nts»)) [Pvar «v2»],Var (Short «v2»))]) -/
def sym2str_v : v :=
  Closure (merge_env example_parser_gen_env_4 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ts"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Nts"))) [ast.Pvar (mlit "v2")], ast.Var (Short (mlit "v2")))])
/- HOL4: example_parser_gen_env_5 = write «sym2str» sym2str_v example_parser_gen_env_4 -/
def example_parser_gen_env_5 : sem_env v :=
  write (mlit "sym2str") sym2str_v example_parser_gen_env_4
/- HOL4: example_parser_gen_env_6 = write_cons «Rule» (2,TypeStamp «Rule» 7 0) example_parser_gen_env_5 -/
def example_parser_gen_env_6 : sem_env v :=
  write_cons (mlit "Rule") (2, TypeStamp (mlit "Rule") 7 0) example_parser_gen_env_5
/- HOL4: rulerhs_v =
  Closure (merge_env example_parser_gen_env_6 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Rule»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def rulerhs_v : v :=
  Closure (merge_env example_parser_gen_env_6 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Rule"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))])
/- HOL4: example_parser_gen_env_7 = write «rulerhs» rulerhs_v example_parser_gen_env_6 -/
def example_parser_gen_env_7 : sem_env v :=
  write (mlit "rulerhs") rulerhs_v example_parser_gen_env_6
/- HOL4: rulelhs_v =
  Closure (merge_env example_parser_gen_env_7 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Rule»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def rulelhs_v : v :=
  Closure (merge_env example_parser_gen_env_7 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Rule"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])
/- HOL4: example_parser_gen_env_8 = write «rulelhs» rulelhs_v example_parser_gen_env_7 -/
def example_parser_gen_env_8 : sem_env v :=
  write (mlit "rulelhs") rulelhs_v example_parser_gen_env_7
/- HOL4: example_parser_gen_env_9 =
  write_cons «Node» (2,TypeStamp «Node» 8 1) (write_cons «Leaf» (1,TypeStamp «Leaf» 8 0) example_parser_gen_env_8) -/
def example_parser_gen_env_9 : sem_env v :=
  write_cons (mlit "Node") (2, TypeStamp (mlit "Node") 8 1) (write_cons (mlit "Leaf") (1, TypeStamp (mlit "Leaf") 8 0) example_parser_gen_env_8)
/- HOL4: ptree2sym_v =
  Closure (merge_env example_parser_gen_env_9 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],Con (SOME (Short «Ts»)) [Var (Short «v1»)]);
        (Pcon (SOME (Short «Node»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Nts»)) [Var (Short «v3»)])]) -/
def ptree2sym_v : v :=
  Closure (merge_env example_parser_gen_env_9 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Ts"))) [ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Nts"))) [ast.Var (Short (mlit "v3"))])])
/- HOL4: example_parser_gen_env_10 = write «ptree2sym» ptree2sym_v example_parser_gen_env_9 -/
def example_parser_gen_env_10 : sem_env v :=
  write (mlit "ptree2sym") ptree2sym_v example_parser_gen_env_9
/- HOL4: the_v =
  Closure (merge_env example_parser_gen_env_10 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «None»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def the_v : v :=
  Closure (merge_env example_parser_gen_env_10 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))])
/- HOL4: example_parser_gen_env_11 = write «the» the_v example_parser_gen_env_10 -/
def example_parser_gen_env_11 : sem_env v :=
  write (mlit "the") the_v example_parser_gen_env_10
/- HOL4: buildtree_v =
  Closure (merge_env example_parser_gen_env_11 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp [Var (Short «take_1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]];
              App Opapp
                [App Opapp
                   [Var (Long «List» (Short «map»));
                    App Opapp [App Opapp [Var (Short «o»); Var (Short «ptree2sym»)]; Var (Short «snd»)]];
                 Var (Short «v2»)]])
          (If (App Equality [Var (Short «v1»); Con (SOME (Short «None»)) []]) (Con (SOME (Short «None»)) [])
             (If (App Equality [Var (Short «v3»); App Opapp [Var (Short «the»); Var (Short «v1»)]])
                (App Opapp
                   [App Opapp [Var (Short «take_1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]];
                    App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v2»)]])
                (Con (SOME (Short «None»)) []))))) -/
def buildtree_v : v :=
  Closure (merge_env example_parser_gen_env_11 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "take_1")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v3"))]], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "o")), ast.Var (Short (mlit "ptree2sym"))], ast.Var (Short (mlit "snd"))]], ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "None"))) []]) (ast.Con (some (Short (mlit "None"))) []) (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.Var (Short (mlit "the")), ast.Var (Short (mlit "v1"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "take_1")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v3"))]], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "snd"))], ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "None"))) [])))))
/- HOL4: example_parser_gen_env_12 = write «buildtree» buildtree_v example_parser_gen_env_11 -/
def example_parser_gen_env_12 : sem_env v :=
  write (mlit "buildtree") buildtree_v example_parser_gen_env_11
/- HOL4: addrule_v =
  Closure (merge_env example_parser_gen_env_12 init_env) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Rule»)) [Pvar «v3»; Pvar «v2»],
            Let (SOME «v1»)
              (App Opapp
                 [App Opapp [Var (Short «buildtree»); Var (Short «v4»)];
                  App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)]])
              (If (App Equality [Var (Short «v1»); Con (SOME (Short «None»)) []]) (Con (SOME (Short «None»)) [])
                 (Con (SOME (Short «Some»))
                    [Con (SOME (Short «Node»))
                       [Var (Short «v3»);
                        App Opapp [Var (Long «List» (Short «rev»)); App Opapp [Var (Short «the»); Var (Short «v1»)]]]])))])) -/
def addrule_v : v :=
  Closure (merge_env example_parser_gen_env_12 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Rule"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "buildtree")), ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "None"))) []]) (ast.Con (some (Short (mlit "None"))) []) (ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Node"))) [ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.App ast.Opapp [ast.Var (Short (mlit "the")), ast.Var (Short (mlit "v1"))]]]])))]))
/- HOL4: example_parser_gen_env_13 = write «addrule» addrule_v example_parser_gen_env_12 -/
def example_parser_gen_env_13 : sem_env v :=
  write (mlit "addrule") addrule_v example_parser_gen_env_12
/- HOL4: stacksyms_v =
  Closure (merge_env example_parser_gen_env_13 init_env) «v1»
    (App Opapp
       [Var (Long «List» (Short «rev»));
        App Opapp
          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v1»)]]]) -/
def stacksyms_v : v :=
  Closure (merge_env example_parser_gen_env_13 init_env) (mlit "v1") (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "fst"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "fst"))], ast.Var (Short (mlit "v1"))]]])
/- HOL4: example_parser_gen_env_14 = write «stacksyms» stacksyms_v example_parser_gen_env_13 -/
def example_parser_gen_env_14 : sem_env v :=
  write (mlit "stacksyms") stacksyms_v example_parser_gen_env_13
/- HOL4: example_parser_gen_env_15 = write_cons «Item» (2,TypeStamp «Item» 9 0) example_parser_gen_env_14 -/
def example_parser_gen_env_15 : sem_env v :=
  write_cons (mlit "Item") (2, TypeStamp (mlit "Item") 9 0) example_parser_gen_env_14
/- HOL4: finditeminrules_v =
  Closure (merge_env example_parser_gen_env_15 init_env) «v10»
    (Fun «v9»
       (Mat (Var (Short «v10»))
          [(Pcon (SOME (Short «Item»)) [Pvar «v8»; Pvar «v7»],
            Mat (Var (Short «v7»))
              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v9»))
                      [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])])])) -/
def finditeminrules_v : v :=
  Closure (merge_env example_parser_gen_env_15 init_env) (mlit "v10") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Item"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])])]))
/- HOL4: example_parser_gen_env_16 = write «finditeminrules» finditeminrules_v example_parser_gen_env_15 -/
def example_parser_gen_env_16 : sem_env v :=
  write (mlit "finditeminrules") finditeminrules_v example_parser_gen_env_15
/- HOL4: itemeqrulelist_v =
  Recclosure (merge_env example_parser_gen_env_16 init_env)
    [(«itemeqrulelist»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 If
                   (App (Arith Not BoolT)
                      [App (Test Equal IntT)
                         [App Opapp
                            [Var (Long «List» (Short «length»));
                             Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]];
                          App Opapp
                            [Var (Long «List» (Short «length»));
                             Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])
                   (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                   (If
                      (App Opapp
                         [App Opapp
                            [Var (Short «finditeminrules»);
                             App Opapp
                               [Var (Long «List» (Short «hd»));
                                Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]]];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
                      (App Opapp
                         [App Opapp
                            [Var (Short «itemeqrulelist»);
                             App Opapp
                               [Var (Long «List» (Short «tl»));
                                Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]]];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
                      (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))])]))] «itemeqrulelist» -/
def itemeqrulelist_v : v :=
  Recclosure (merge_env example_parser_gen_env_16 init_env) [((mlit "itemeqrulelist"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.IntT) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]]) (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "finditeminrules")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "itemeqrulelist")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "tl"))), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))])]))] (mlit "itemeqrulelist")
/- HOL4: example_parser_gen_env_17 = write «itemeqrulelist» itemeqrulelist_v example_parser_gen_env_16 -/
def example_parser_gen_env_17 : sem_env v :=
  write (mlit "itemeqrulelist") itemeqrulelist_v example_parser_gen_env_16
/- HOL4: example_parser_gen_env_18 =
  write_cons «Na» (0,TypeStamp «Na» 10 2)
    (write_cons «Goto» (1,TypeStamp «Goto» 10 1)
       (write_cons «Reduce» (1,TypeStamp «Reduce» 10 0) example_parser_gen_env_17)) -/
def example_parser_gen_env_18 : sem_env v :=
  write_cons (mlit "Na") (0, TypeStamp (mlit "Na") 10 2) (write_cons (mlit "Goto") (1, TypeStamp (mlit "Goto") 10 1) (write_cons (mlit "Reduce") (1, TypeStamp (mlit "Reduce") 10 0) example_parser_gen_env_17))
/- HOL4: getstate_v =
  Closure (merge_env example_parser_gen_env_18 init_env) «v13»
    (Fun «v11»
       (Fun «v12»
          (Mat (Var (Short «v13»))
             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
               Let (SOME «v8_%%genvar%%2487_»)
                 (App Opapp [App Opapp [Var (Short «v10»); Var (Short «v11»)]; Var (Short «v12»)])
                 (Let (SOME «v7_%%genvar%%2488_»)
                    (App Opapp
                       [App Opapp [Var (Short «v9»); Var (Short «v11»)];
                        App Opapp [Var (Short «sym2str»); Var (Short «v12»)]])
                    (Mat (Var (Short «v8_%%genvar%%2487_»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «v7_%%genvar%%2488_»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Na»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                             If
                               (App (Test Equal IntT)
                                  [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7_%%genvar%%2488_»)];
                                   Lit (IntLit 1)])
                               (Con (SOME (Short «Reduce»))
                                  [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7_%%genvar%%2488_»)]])
                               (Con (SOME (Short «Na»)) []))]);
                        (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                         Mat (Var (Short «v7_%%genvar%%2488_»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Goto»)) [Var (Short «v8_%%genvar%%2487_»)]);
                            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                             If
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «itemeqrulelist»);
                                      Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]];
                                   Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])
                               (Con (SOME (Short «Reduce»))
                                  [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7_%%genvar%%2488_»)]])
                               (Con (SOME (Short «Na»)) []))])])))]))) -/
def getstate_v : v :=
  Closure (merge_env example_parser_gen_env_18 init_env) (mlit "v13") (ast.Fun (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon none [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Let (some (mlit "v8_%%genvar%%2487_")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))]) (ast.Let (some (mlit "v7_%%genvar%%2488_")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v11"))], ast.App ast.Opapp [ast.Var (Short (mlit "sym2str")), ast.Var (Short (mlit "v12"))]]) (ast.Mat (ast.Var (Short (mlit "v8_%%genvar%%2487_"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v7_%%genvar%%2488_"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Na"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v7_%%genvar%%2488_"))], ast.Lit (ast.IntLit 1)]) (ast.Con (some (Short (mlit "Reduce"))) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Var (Short (mlit "v7_%%genvar%%2488_"))]]) (ast.Con (some (Short (mlit "Na"))) []))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7_%%genvar%%2488_"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Goto"))) [ast.Var (Short (mlit "v8_%%genvar%%2487_"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "itemeqrulelist")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]]) (ast.Con (some (Short (mlit "Reduce"))) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Var (Short (mlit "v7_%%genvar%%2488_"))]]) (ast.Con (some (Short (mlit "Na"))) []))])])))])))
/- HOL4: example_parser_gen_env_19 = write «getstate» getstate_v example_parser_gen_env_18 -/
def example_parser_gen_env_19 : sem_env v :=
  write (mlit "getstate") getstate_v example_parser_gen_env_18
/- HOL4: stacksyms_1_v =
  Closure (merge_env example_parser_gen_env_19 init_env) «v1»
    (App Opapp
       [Var (Long «List» (Short «rev»));
        App Opapp
          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v1»)]]]) -/
def stacksyms_1_v : v :=
  Closure (merge_env example_parser_gen_env_19 init_env) (mlit "v1") (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "fst"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "fst"))], ast.Var (Short (mlit "v1"))]]])
/- HOL4: example_parser_gen_env_20 = write «stacksyms_1» stacksyms_1_v example_parser_gen_env_19 -/
def example_parser_gen_env_20 : sem_env v :=
  write (mlit "stacksyms_1") stacksyms_1_v example_parser_gen_env_19
/- HOL4: exitcond_v =
  Closure (merge_env example_parser_gen_env_20 init_env) «v8»
    (Fun «v7»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v7»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Log Andalso
                      (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v2»); Con (SOME (Short «[]»)) []]])
                         (App Equality
                            [App Opapp [Var (Short «stacksyms_1»); Var (Short «v2»)];
                             Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]))
                      (App Equality
                         [Var (Short «v4»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Ts»)) [Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]))])])])) -/
def exitcond_v : v :=
  Closure (merge_env example_parser_gen_env_20 init_env) (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log ast.Andalso (ast.Log ast.Andalso (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App ast.Equality [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]) (ast.App ast.Equality [ast.App ast.Opapp [ast.Var (Short (mlit "stacksyms_1")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]])) (ast.App ast.Equality [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Ts"))) [ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "[]"))) []]]))])])]))
/- HOL4: example_parser_gen_env_21 = write «exitcond» exitcond_v example_parser_gen_env_20 -/
def example_parser_gen_env_21 : sem_env v :=
  write (mlit "exitcond") exitcond_v example_parser_gen_env_20
/- HOL4: init_v =
  Closure (merge_env example_parser_gen_env_21 init_env) «v1»
    (Fun «v2»
       (Con NONE
          [Var (Short «v2»);
           Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]])) -/
def init_v : v :=
  Closure (merge_env example_parser_gen_env_21 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con none [ast.Var (Short (mlit "v2")), ast.Con none [ast.Con (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]]]))
/- HOL4: example_parser_gen_env_22 = write «init» init_v example_parser_gen_env_21 -/
def example_parser_gen_env_22 : sem_env v :=
  write (mlit "init") init_v example_parser_gen_env_21
/- HOL4: doreduce_v =
  Closure (merge_env example_parser_gen_env_22 init_env) «v20»
    (Fun «v»
       (Fun «v21»
          (Mat (Var (Short «v»))
             [(Pcon NONE [Pvar «v19»; Pvar «v18»],
               Mat (Var (Short «v19»))
                 [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                  (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                   Mat (Var (Short «v18»))
                     [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                       Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                          (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                           Mat (Var (Short «v13»))
                             [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                               If (App Opapp [Var (Short «isnontmnlsym»); Var (Short «v17»)])
                                 (Con (SOME (Short «None»)) [])
                                 (Let (SOME «v9_%%genvar%%2727_») (App Opapp [Var (Short «rulelhs»); Var (Short «v21»)])
                                    (Let (SOME «v8_%%genvar%%2728_»)
                                       (App Opapp [Var (Short «rulerhs»); Var (Short «v21»)])
                                       (Let (SOME «v7»)
                                          (App Opapp
                                             [App Opapp [Var (Short «addrule»); Var (Short «v15»)]; Var (Short «v21»)])
                                          (Mat (Var (Short «v7»))
                                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                              (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                               Let (SOME «v5»)
                                                 (App Opapp
                                                    [App Opapp [Var (Short «pop»); Var (Short «v15»)];
                                                     App Opapp
                                                       [Var (Long «List» (Short «length»));
                                                        Var (Short «v8_%%genvar%%2728_»)]])
                                                 (Let (SOME «v4»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «pop»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE [Var (Short «v11»); Var (Short «v10»)];
                                                              Var (Short «v12»)]];
                                                        App Opapp
                                                          [Var (Long «List» (Short «length»));
                                                           Var (Short «v8_%%genvar%%2728_»)]])
                                                    (If (App Equality [Var (Short «v4»); Con (SOME (Short «[]»)) []])
                                                       (Con (SOME (Short «None»)) [])
                                                       (Let (SOME «v3»)
                                                          (App Opapp
                                                             [Var (Short «snd»);
                                                              App Opapp
                                                                [Var (Long «List» (Short «hd»)); Var (Short «v4»)]])
                                                          (Let (SOME «v2»)
                                                             (App Opapp
                                                                [App Opapp
                                                                   [App Opapp [Var (Short «fst»); Var (Short «v20»)];
                                                                    Var (Short «v3»)];
                                                                 Con (SOME (Short «Nts»))
                                                                   [Var (Short «v9_%%genvar%%2727_»)]])
                                                             (If
                                                                (App Equality
                                                                   [Var (Short «v2»); Con (SOME (Short «[]»)) []])
                                                                (Con (SOME (Short «None»)) [])
                                                                (Let (SOME «v1»)
                                                                   (Con NONE
                                                                      [Con (SOME (Short «Nts»))
                                                                         [Var (Short «v9_%%genvar%%2727_»)];
                                                                       Var (Short «v2»)])
                                                                   (Con (SOME (Short «Some»))
                                                                      [Con NONE
                                                                         [Con (SOME (Short «::»))
                                                                            [Var (Short «v17»); Var (Short «v16»)];
                                                                          Con NONE
                                                                            [App ListAppend
                                                                               [Con (SOME (Short «::»))
                                                                                  [Con NONE
                                                                                     [Var (Short «v1»);
                                                                                      Var (Short «v6»)];
                                                                                   Con (SOME (Short «[]»)) []];
                                                                                Var (Short «v5»)];
                                                                             App Opapp
                                                                               [App Opapp
                                                                                  [Var (Short «push»); Var (Short «v4»)];
                                                                                Var (Short «v1»)]]]]))))))))])))))])])])])]))) -/
def doreduce_v : v :=
  Closure (merge_env example_parser_gen_env_22 init_env) (mlit "v20") (ast.Fun (mlit "v") (ast.Fun (mlit "v21") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon none [ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon none [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14")], ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "isnontmnlsym")), ast.Var (Short (mlit "v17"))]) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "v9_%%genvar%%2727_")) (ast.App ast.Opapp [ast.Var (Short (mlit "rulelhs")), ast.Var (Short (mlit "v21"))]) (ast.Let (some (mlit "v8_%%genvar%%2728_")) (ast.App ast.Opapp [ast.Var (Short (mlit "rulerhs")), ast.Var (Short (mlit "v21"))]) (ast.Let (some (mlit "v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "addrule")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v21"))]) (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v6")], ast.Let (some (mlit "v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pop")), ast.Var (Short (mlit "v15"))], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v8_%%genvar%%2728_"))]]) (ast.Let (some (mlit "v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pop")), ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v12"))]], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "v8_%%genvar%%2728_"))]]) (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "snd")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Var (Short (mlit "v4"))]]) (ast.Let (some (mlit "v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v20"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Nts"))) [ast.Var (Short (mlit "v9_%%genvar%%2727_"))]]) (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "v1")) (ast.Con none [ast.Con (some (Short (mlit "Nts"))) [ast.Var (Short (mlit "v9_%%genvar%%2727_"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))], ast.Con none [ast.App ast.ListAppend [ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v5"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "push")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]]]]))))))))])))))])])])])])))
/- HOL4: example_parser_gen_env_23 = write «doreduce» doreduce_v example_parser_gen_env_22 -/
def example_parser_gen_env_23 : sem_env v :=
  write (mlit "doreduce") doreduce_v example_parser_gen_env_22
/- HOL4: parse_v =
  Closure (merge_env example_parser_gen_env_23 init_env) «v20»
    (Fun «v»
       (Mat (Var (Short «v»))
          [(Pcon NONE [Pvar «v19»; Pvar «v18»],
            Mat (Var (Short «v18»))
              [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                Mat (Var (Short «v16»))
                  [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                   (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                        Mat (Var (Short «v20»))
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                            Mat (Var (Short «v19»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                                Mat (Var (Short «v9»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «getstate»); Var (Short «v11»)]; Var (Short «v12»)];
                                          Var (Short «v10»)])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon (SOME (Short «Reduce»)) [Pvar «v1»],
                                           App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «doreduce»); Var (Short «v11»)];
                                                 Con NONE
                                                   [Con (SOME (Short «::»))
                                                      [Var (Short «v10»); Con (SOME (Short «[]»)) []];
                                                    Con NONE
                                                      [Var (Short «v17»);
                                                       Con (SOME (Short «::»))
                                                         [Con NONE [Var (Short «v13»); Var (Short «v12»)];
                                                          Var (Short «v14»)]]]]; Var (Short «v1»)]);
                                          (Pcon (SOME (Short «Goto»)) [Pvar «v2»],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «Na»)) [],Con (SOME (Short «None»)) [])]));
                                   (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                                    Let (SOME «v6»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «getstate»); Var (Short «v11»)]; Var (Short «v12»)];
                                          Var (Short «v10»)])
                                      (Mat (Var (Short «v6»))
                                         [(Pcon (SOME (Short «Reduce»)) [Pvar «v4»],
                                           App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «doreduce»); Var (Short «v11»)];
                                                 Con NONE
                                                   [Con (SOME (Short «::»))
                                                      [Var (Short «v10»);
                                                       Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v7»)]];
                                                    Con NONE
                                                      [Var (Short «v17»);
                                                       Con (SOME (Short «::»))
                                                         [Con NONE [Var (Short «v13»); Var (Short «v12»)];
                                                          Var (Short «v14»)]]]]; Var (Short «v4»)]);
                                          (Pcon (SOME (Short «Goto»)) [Pvar «v5»],
                                           If (App Opapp [Var (Short «isnontmnlsym»); Var (Short «v10»)])
                                             (Con (SOME (Short «None»)) [])
                                             (Con (SOME (Short «Some»))
                                                [Con NONE
                                                   [Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v7»)];
                                                    Con NONE
                                                      [Con (SOME (Short «::»))
                                                         [Con NONE
                                                            [Con NONE [Var (Short «v10»); Var (Short «v5»)];
                                                             Con (SOME (Short «Leaf»))
                                                               [App Opapp [Var (Short «sym2str»); Var (Short «v10»)]]];
                                                          Var (Short «v17»)];
                                                       App Opapp
                                                         [App Opapp
                                                            [Var (Short «push»);
                                                             Con (SOME (Short «::»))
                                                               [Con NONE [Var (Short «v13»); Var (Short «v12»)];
                                                                Var (Short «v14»)]];
                                                          Con NONE [Var (Short «v10»); Var (Short «v5»)]]]]]));
                                          (Pcon (SOME (Short «Na»)) [],Con (SOME (Short «None»)) [])]))])])])])])])])) -/
def parse_v : v :=
  Closure (merge_env example_parser_gen_env_23 init_env) (mlit "v20") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon none [ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon none [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.Mat (ast.Var (Short (mlit "v16"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12")], ast.Mat (ast.Var (Short (mlit "v20"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "getstate")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v10"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Reduce"))) [ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "doreduce")), ast.Var (Short (mlit "v11"))], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v10")), ast.Con (some (Short (mlit "[]"))) []], ast.Con none [ast.Var (Short (mlit "v17")), ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v14"))]]]], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Goto"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Na"))) [], ast.Con (some (Short (mlit "None"))) [])])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Let (some (mlit "v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "getstate")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v10"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Reduce"))) [ast.Pvar (mlit "v4")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "doreduce")), ast.Var (Short (mlit "v11"))], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v10")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]], ast.Con none [ast.Var (Short (mlit "v17")), ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v14"))]]]], ast.Var (Short (mlit "v4"))]), (ast.Pcon (some (Short (mlit "Goto"))) [ast.Pvar (mlit "v5")], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "isnontmnlsym")), ast.Var (Short (mlit "v10"))]) (ast.Con (some (Short (mlit "None"))) []) (ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Con none [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "Leaf"))) [ast.App ast.Opapp [ast.Var (Short (mlit "sym2str")), ast.Var (Short (mlit "v10"))]]], ast.Var (Short (mlit "v17"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "push")), ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v14"))]], ast.Con none [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v5"))]]]]])), (ast.Pcon (some (Short (mlit "Na"))) [], ast.Con (some (Short (mlit "None"))) [])]))])])])])])])]))
/- HOL4: example_parser_gen_env_24 = write «parse» parse_v example_parser_gen_env_23 -/
def example_parser_gen_env_24 : sem_env v :=
  write (mlit "parse") parse_v example_parser_gen_env_23
/- HOL4: parser_v =
  Closure (merge_env example_parser_gen_env_24 init_env) «v28»
    (Fun «v26»
       (Fun «v27»
          (Mat (Var (Short «v28»))
             [(Pcon NONE [Pvar «v25»; Pvar «v24»],
               Mat (Var (Short «v24»))
                 [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                   Let (SOME «v13»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «owhile»);
                               Fun «v15»
                                 (Mat (Var (Short «v15»))
                                    [(Pcon (SOME (Short «None»)) [],
                                      App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                                      App (Arith Not BoolT)
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «exitcond»);
                                               Con NONE
                                                 [Var (Short «v23»); Con (SOME (Short «Nts»)) [Var (Short «v22»)]]];
                                            Var (Short «v14»)]])])];
                            Fun «v21»
                              (Mat (Var (Short «v21»))
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                                   Mat (Var (Short «v20»))
                                     [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                       Mat (Var (Short «v18»))
                                         [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                           App Opapp
                                             [App Opapp [Var (Short «parse»); Var (Short «v26»)];
                                              Con NONE
                                                [Var (Short «v19»); Con NONE [Var (Short «v17»); Var (Short «v16»)]]])])])])];
                         Con (SOME (Short «Some»))
                           [App Opapp [App Opapp [Var (Short «init»); Var (Short «v25»)]; Var (Short «v27»)]]])
                     (Mat (Var (Short «v13»))
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                          Mat (Var (Short «v12»))
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «None»)) []]);
                             (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                              Mat (Var (Short «v11»))
                                [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                  Mat (Var (Short «v9»))
                                    [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                      Mat (Var (Short «v8»))
                                        [(Pcon (SOME (Short «[]»)) [],
                                          Con (SOME (Short «Some»)) [Con (SOME (Short «None»)) []]);
                                         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                                          Mat (Var (Short «v5»))
                                            [(Pcon (SOME (Short «[]»)) [],
                                              Mat (Var (Short «v6»))
                                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                  Con (SOME (Short «Some»))
                                                    [Con (SOME (Short «Some»)) [Var (Short «v1»)]])]);
                                             (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                              Con (SOME (Short «Some»)) [Con (SOME (Short «None»)) []])])])])])])]))])]))) -/
def parser_v : v :=
  Closure (merge_env example_parser_gen_env_24 init_env) (mlit "v28") (ast.Fun (mlit "v26") (ast.Fun (mlit "v27") (ast.Mat (ast.Var (Short (mlit "v28"))) [(ast.Pcon none [ast.Pvar (mlit "v25"), ast.Pvar (mlit "v24")], ast.Mat (ast.Var (Short (mlit "v24"))) [(ast.Pcon none [ast.Pvar (mlit "v23"), ast.Pvar (mlit "v22")], ast.Let (some (mlit "v13")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "owhile")), ast.Fun (mlit "v15") (ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v14")], ast.App (ast.Arith ast.Not ast.BoolT) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exitcond")), ast.Con none [ast.Var (Short (mlit "v23")), ast.Con (some (Short (mlit "Nts"))) [ast.Var (Short (mlit "v22"))]]], ast.Var (Short (mlit "v14"))]])])], ast.Fun (mlit "v21") (ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v20")], ast.Mat (ast.Var (Short (mlit "v20"))) [(ast.Pcon none [ast.Pvar (mlit "v19"), ast.Pvar (mlit "v18")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon none [ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "parse")), ast.Var (Short (mlit "v26"))], ast.Con none [ast.Var (Short (mlit "v19")), ast.Con none [ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v16"))]]])])])])], ast.Con (some (Short (mlit "Some"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "init")), ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v27"))]]]) (ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v12")], ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "None"))) []]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon none [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "None"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v1"))]])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "None"))) []])])])])])])]))])])))
/- HOL4: example_parser_gen_env_25 = write «parser» parser_v example_parser_gen_env_24 -/
def example_parser_gen_env_25 : sem_env v :=
  write (mlit "parser") parser_v example_parser_gen_env_24
/- HOL4: ∀ffi po.
    example_parser_gen_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_parser_gen_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_parser_gen_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_parser_gen_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_parser_gen_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_parser_gen_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_parser_gen_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_parser_gen_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 10, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_parser_gen_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 11; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_parser_gen_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 11, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_the_code : ast.exp
  temp_take_1_code : ast.exp
  temp_sym2str_code : ast.exp
  temp_stacksyms_code : ast.exp
  temp_stacksyms_1_code : ast.exp
  temp_rulerhs_code : ast.exp
  temp_rulelhs_code : ast.exp
  temp_push_code : ast.exp
  temp_ptree2sym_code : ast.exp
  temp_parser_code : ast.exp
  temp_parse_code : ast.exp
  temp_isnontmnlsym_code : ast.exp
  temp_init_code : ast.exp
  temp_getstate_code : ast.exp
  temp_finditeminrules_code : ast.exp
  temp_exitcond_code : ast.exp
  temp_doreduce_code : ast.exp
  temp_buildtree_code : ast.exp
  temp_addrule_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_parser_gen$@temp____the_code____ : exp -/
def temp_the_code : ast.exp := temporaryCode.temp_the_code
/- HOL4: example_parser_gen$@temp____take_1_code____ : exp -/
def temp_take_1_code : ast.exp := temporaryCode.temp_take_1_code
/- HOL4: example_parser_gen$@temp____sym2str_code____ : exp -/
def temp_sym2str_code : ast.exp := temporaryCode.temp_sym2str_code
/- HOL4: example_parser_gen$@temp____stacksyms_code____ : exp -/
def temp_stacksyms_code : ast.exp := temporaryCode.temp_stacksyms_code
/- HOL4: example_parser_gen$@temp____stacksyms_1_code____ : exp -/
def temp_stacksyms_1_code : ast.exp := temporaryCode.temp_stacksyms_1_code
/- HOL4: example_parser_gen$@temp____rulerhs_code____ : exp -/
def temp_rulerhs_code : ast.exp := temporaryCode.temp_rulerhs_code
/- HOL4: example_parser_gen$@temp____rulelhs_code____ : exp -/
def temp_rulelhs_code : ast.exp := temporaryCode.temp_rulelhs_code
/- HOL4: example_parser_gen$@temp____push_code____ : exp -/
def temp_push_code : ast.exp := temporaryCode.temp_push_code
/- HOL4: example_parser_gen$@temp____ptree2sym_code____ : exp -/
def temp_ptree2sym_code : ast.exp := temporaryCode.temp_ptree2sym_code
/- HOL4: example_parser_gen$@temp____parser_code____ : exp -/
def temp_parser_code : ast.exp := temporaryCode.temp_parser_code
/- HOL4: example_parser_gen$@temp____parse_code____ : exp -/
def temp_parse_code : ast.exp := temporaryCode.temp_parse_code
/- HOL4: example_parser_gen$@temp____isnontmnlsym_code____ : exp -/
def temp_isnontmnlsym_code : ast.exp := temporaryCode.temp_isnontmnlsym_code
/- HOL4: example_parser_gen$@temp____init_code____ : exp -/
def temp_init_code : ast.exp := temporaryCode.temp_init_code
/- HOL4: example_parser_gen$@temp____getstate_code____ : exp -/
def temp_getstate_code : ast.exp := temporaryCode.temp_getstate_code
/- HOL4: example_parser_gen$@temp____finditeminrules_code____ : exp -/
def temp_finditeminrules_code : ast.exp := temporaryCode.temp_finditeminrules_code
/- HOL4: example_parser_gen$@temp____exitcond_code____ : exp -/
def temp_exitcond_code : ast.exp := temporaryCode.temp_exitcond_code
/- HOL4: example_parser_gen$@temp____doreduce_code____ : exp -/
def temp_doreduce_code : ast.exp := temporaryCode.temp_doreduce_code
/- HOL4: example_parser_gen$@temp____buildtree_code____ : exp -/
def temp_buildtree_code : ast.exp := temporaryCode.temp_buildtree_code
/- HOL4: example_parser_gen$@temp____addrule_code____ : exp -/
def temp_addrule_code : ast.exp := temporaryCode.temp_addrule_code

/- HOL4: PRECONDITION (the_side v) ⊢
  (Eq (OPTION_TYPE a) v ⟶ a) THE the_v -/
theorem the_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : Option α) :
    PRECONDITION (the_side v0) →
    Arrow (ml_translator.Eq (OPTION_TYPE a) v0) a THE the_v := by
  rintro ⟨_,_,rfl⟩
  apply Aux.M7PartB.closure
  rintro _ w ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env example_parser_gen_env_10 init_env).c (Short (mlit "None")) =
      some (0, TypeStamp (mlit "None") 2 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_parser_gen_env_10 init_env).c (Short (mlit "Some")) =
      some (1, TypeStamp (mlit "Some") 2 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  obtain ⟨u,rfl,hu⟩ := hw
  apply Aux.M7PartB.casesVar
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
  · apply Exists.intro
    apply Exists.intro
    constructor
    · intro j
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
      rfl
    · apply Aux.M7PartB.readVar hu
      repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

end example_parser_gen

namespace Aux.M7PartB
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen slr_parser_gen std_prelude
open ml_translator hiding Eq And

theorem firstArrow {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by
  apply closure
  intro p w hw
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · apply hit
  intro u z hu hz
  apply readVar hu
  repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem takeAt {α : Type} (a : α → v → Prop) (v0 : Nat) (v1 : List α) :
    PRECONDITION (take1_side v0 v1) →
    Arrow (ml_translator.Eq NUM v0) (Arrow (ml_translator.Eq (LIST_TYPE a) v1) (LIST_TYPE a))
      slr_parser_gen.take1 take1_v := by
  intro h
  induction v0 generalizing v1 with
  | zero =>
    intro n
    apply Aux.M7PartB.recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w xs ⟨rfl,hw⟩
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
      ?_ (fun e => False.elim (e rfl))
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    intro _
    cases v1 with
    | nil =>
      rw [LIST_TYPE] at hw
      subst w
      refine Aux.M7PartB.nilCase ?_ ?_ ?_ (Aux.M7PartB.nilList a ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    | cons x xs =>
      obtain ⟨z,t,rfl,hz,ht⟩ := hw
      rw [slr_parser_gen.take1, if_pos rfl]
      refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
        (Aux.M7PartB.nilList a ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | succ n ih =>
    cases v1 with
    | nil => simp [PRECONDITION,take1_side] at h
    | cons x xs =>
      have recCall := ih xs h.2
      intro m
      apply Aux.M7PartB.recAt
      rintro u ⟨rfl,hu⟩
      apply Eval_Fun
      rintro w ys ⟨rfl,hw⟩
      obtain ⟨z,t,rfl,hz,ht⟩ := hw
      rw [slr_parser_gen.take1, if_neg (Nat.succ_ne_zero n)]
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
        (fun e => False.elim (Nat.succ_ne_zero _ e)) ?_
      · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      intro _
      refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
        (Aux.M5PartA.ifBool
          (Eval_NUM_EQ _ _ _ (n+1) 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
          (fun e => False.elim (Nat.succ_ne_zero _ e)) ?_)
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      intro _
      refine Aux.M7PartB.consList (Aux.M7PartB.readVar hz ?_)
        (Eval_Arrow _ _ _ _ _ _ xs
          (Eval_Arrow _ _ slr_parser_gen.take1 _ _ _ n (Aux.M7PartB.readVar recCall ?_)
            (Eval_Eq _ _ NUM n (Eval_NUM_SUB _ _ _ 1 (n+1)
              (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 1) (by unfold PRECONDITION; omega))))
          (Eval_Eq _ _ _ xs (Aux.M7PartB.readVar ht ?_))) ?_
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- HOL4: PRECONDITION (take_1_side v2 v1) ⊢
  (Eq NUM v2 ⟶ Eq (LIST_TYPE a) v1 ⟶ OPTION_TYPE (LIST_TYPE a)) take take_1_v -/
theorem take_1_v_thm {α : Type} (a : α → v → Prop) (v2 : Nat) (v1 : List α) :
    PRECONDITION (take_1_side v2 v1) →
    Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (LIST_TYPE a) v1)
      (OPTION_TYPE (LIST_TYPE a))) slr_parser_gen.take take_1_v := by
  intro h
  apply closure
  rintro _ u ⟨rfl,hu⟩
  apply Eval_Fun
  rintro w _ ⟨rfl,hw⟩
  rw [slr_parser_gen.take]
  refine Aux.M5PartA.ifBool (Eval_NUM_GREATER_EQ _ _ _ (LENGTH v1) v2
    (Eval_Arrow _ _ LENGTH _ _ _ v1 (readVar (lengthArrow a) ?_) (readVar hw ?_))
    (readVar hu ?_)) ?_ ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide))
  · intro he
    rw [if_pos he]
    refine con1 (Eval_Arrow _ _ _ _ _ _ v1
      (Eval_Arrow _ _ slr_parser_gen.take1 _ _ _ v2 (readVar (takeAt a v2 v1 (h he)) ?_)
        (Eval_Eq _ _ _ v2 (readVar hu ?_))) (Eval_Eq _ _ _ v1 (readVar hw ?_)))
      (t := TypeStamp (mlit "Some") 2 1) ?_ (fun z hz => ⟨z,rfl,hz⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · intro he
    rw [if_neg he]
    refine con0 (t := TypeStamp (mlit "None") 2 0) ?_ rfl
    repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: PRECONDITION (take1_side v0 v) ⊢
  (Eq NUM v0 ⟶ Eq (LIST_TYPE a) v ⟶ LIST_TYPE a) take1 take1_v -/
theorem take1_v_thm {α : Type} (a : α → v → Prop) (v0 : Nat) (v1 : List α) :
    PRECONDITION (take1_side v0 v1) →
    Arrow (ml_translator.Eq NUM v0) (Arrow (ml_translator.Eq (LIST_TYPE a) v1) (LIST_TYPE a))
      slr_parser_gen.take1 take1_v := by
  intro h
  induction v0 generalizing v1 with
  | zero =>
    intro n
    apply Aux.M7PartB.recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w xs ⟨rfl,hw⟩
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
      ?_ (fun e => False.elim (e rfl))
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    intro _
    cases v1 with
    | nil =>
      rw [LIST_TYPE] at hw
      subst w
      refine Aux.M7PartB.nilCase ?_ ?_ ?_ (Aux.M7PartB.nilList a ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    | cons x xs =>
      obtain ⟨z,t,rfl,hz,ht⟩ := hw
      rw [slr_parser_gen.take1, if_pos rfl]
      refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
        (Aux.M7PartB.nilList a ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | succ n ih =>
    cases v1 with
    | nil => simp [PRECONDITION,take1_side] at h
    | cons x xs =>
      have recCall := ih xs h.2
      intro m
      apply Aux.M7PartB.recAt
      rintro u ⟨rfl,hu⟩
      apply Eval_Fun
      rintro w ys ⟨rfl,hw⟩
      obtain ⟨z,t,rfl,hz,ht⟩ := hw
      rw [slr_parser_gen.take1, if_neg (Nat.succ_ne_zero n)]
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
        (fun e => False.elim (Nat.succ_ne_zero _ e)) ?_
      · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      intro _
      refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
        (Aux.M5PartA.ifBool
          (Eval_NUM_EQ _ _ _ (n+1) 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
          (fun e => False.elim (Nat.succ_ne_zero _ e)) ?_)
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      intro _
      refine Aux.M7PartB.consList (Aux.M7PartB.readVar hz ?_)
        (Eval_Arrow _ _ _ _ _ _ xs
          (Eval_Arrow _ _ slr_parser_gen.take1 _ _ _ n (Aux.M7PartB.readVar recCall ?_)
            (Eval_Eq _ _ NUM n (Eval_NUM_SUB _ _ _ 1 (n+1)
              (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 1) (by unfold PRECONDITION; omega))))
          (Eval_Eq _ _ _ xs (Aux.M7PartB.readVar ht ?_))) ?_
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (SLR_PARSER_GEN_SYMBOL_TYPE ⟶ LIST_TYPE CHAR) sym2Str sym2str_v -/
theorem sym2str_v_thm :
    Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE CHAR) sym2Str sym2str_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env example_parser_gen_env_4 init_env).c (Short (mlit "Ts")) =
      some (1, TypeStamp (mlit "Ts") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_parser_gen_env_4 init_env).c (Short (mlit "Nts")) =
      some (1, TypeStamp (mlit "Nts") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | TS s =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | NTS s =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (LIST_TYPE (PAIR_TYPE (PAIR_TYPE a b) c) ⟶ LIST_TYPE a) stackSyms stacksyms_v -/
theorem stacksyms_v_thm {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE (PAIR_TYPE a b) c)) (LIST_TYPE a) stackSyms stacksyms_v := by
  apply closure
  intro xs w hw
  let d := PAIR_TYPE a b
  refine Eval_Arrow _ _ REVERSE _ _ _ (MAP Prod.fst (MAP Prod.fst xs))
    (readVar (revArrow a) ?_)
    (Eval_Arrow _ _ _ _ _ _ (MAP Prod.fst xs)
      (Eval_Arrow _ _ MAP _ _ _ Prod.fst (readVar (mapAt d a (MAP Prod.fst xs)) ?_)
        (readVar (firstArrow a b) ?_))
      (Eval_Eq _ _ _ (MAP Prod.fst xs)
        (Eval_Arrow _ _ _ _ _ _ xs
          (Eval_Arrow _ _ MAP _ _ _ Prod.fst (readVar (mapAt (PAIR_TYPE d c) d xs) ?_)
            (readVar (firstArrow d c) ?_))
          (Eval_Eq _ _ _ xs (readVar hw ?_)))))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide)

/- HOL4: (LIST_TYPE (PAIR_TYPE (PAIR_TYPE a b) c) ⟶ LIST_TYPE a) stackSyms stacksyms_1_v -/
theorem stacksyms_1_v_thm {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE (PAIR_TYPE a b) c)) (LIST_TYPE a) stackSyms stacksyms_1_v := by
  apply closure
  intro xs w hw
  let d := PAIR_TYPE a b
  refine Eval_Arrow _ _ REVERSE _ _ _ (MAP Prod.fst (MAP Prod.fst xs))
    (readVar (revArrow a) ?_)
    (Eval_Arrow _ _ _ _ _ _ (MAP Prod.fst xs)
      (Eval_Arrow _ _ MAP _ _ _ Prod.fst (readVar (mapAt d a (MAP Prod.fst xs)) ?_)
        (readVar (firstArrow a b) ?_))
      (Eval_Eq _ _ _ (MAP Prod.fst xs)
        (Eval_Arrow _ _ _ _ _ _ xs
          (Eval_Arrow _ _ MAP _ _ _ Prod.fst (readVar (mapAt (PAIR_TYPE d c) d xs) ?_)
            (readVar (firstArrow d c) ?_))
          (Eval_Eq _ _ _ xs (readVar hw ?_)))))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide)

/- HOL4: (SLR_PARSER_GEN_RULE_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) ruleRhs rulerhs_v -/
theorem rulerhs_v_thm :
    Arrow SLR_PARSER_GEN_RULE_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) ruleRhs rulerhs_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env example_parser_gen_env_6 init_env).c (Short (mlit "Rule")) =
      some (2, TypeStamp (mlit "Rule") 7 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | rule s t =>
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hz
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (SLR_PARSER_GEN_RULE_TYPE ⟶ LIST_TYPE CHAR) ruleLhs rulelhs_v -/
theorem rulelhs_v_thm :
    Arrow SLR_PARSER_GEN_RULE_TYPE (LIST_TYPE CHAR) ruleLhs rulelhs_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env example_parser_gen_env_7 init_env).c (Short (mlit "Rule")) =
      some (2, TypeStamp (mlit "Rule") 7 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | rule s t =>
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (LIST_TYPE a ⟶ a ⟶ LIST_TYPE a) push push_v -/
theorem push_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow a (LIST_TYPE a)) slr_parser_gen.push push_v := by
  apply Aux.M7PartB.closure
  intro xs w hw
  apply Eval_Fun
  intro u x hx
  refine Aux.M7PartB.consList (Aux.M7PartB.readVar hx ?_) (Aux.M7PartB.readVar hw ?_) ?_
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (SLR_PARSER_GEN_PTREE_TYPE ⟶ SLR_PARSER_GEN_SYMBOL_TYPE) ptree2Sym ptree2sym_v -/
theorem ptree2sym_v_thm :
    Arrow SLR_PARSER_GEN_PTREE_TYPE SLR_PARSER_GEN_SYMBOL_TYPE ptree2Sym ptree2sym_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env example_parser_gen_env_9 init_env).c (Short (mlit "Leaf")) =
      some (1, TypeStamp (mlit "Leaf") 8 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_parser_gen_env_9 init_env).c (Short (mlit "Node")) =
      some (2, TypeStamp (mlit "Node") 8 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | Leaf t =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · refine Aux.M7PartB.con1 (t := TypeStamp (mlit "Ts") 6 0)
          (Aux.M7PartB.readVar hu ?_) ?_ (fun x h => ⟨x,rfl,h⟩)
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | Node t xs =>
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · refine Aux.M7PartB.con1 (t := TypeStamp (mlit "Nts") 6 1)
          (Aux.M7PartB.readVar hu ?_) ?_ (fun x h => ⟨x,rfl,h⟩)
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (LIST_TYPE a ⟶ NUM ⟶ LIST_TYPE a) pop pop_v -/
theorem pop_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM (LIST_TYPE a)) slr_parser_gen.pop pop_v := by
  intro xs
  induction xs with
  | nil =>
    apply Aux.M7PartB.recAt
    intro w hw
    rw [LIST_TYPE] at hw
    subst w
    apply Eval_Fun
    intro u n hn
    refine Aux.M7PartB.nilCase ?_ ?_ ?_ (Aux.M7PartB.nilList a ?_)
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | cons x xs ih =>
    apply Aux.M7PartB.recAt
    intro w hw
    obtain ⟨z,t,rfl,hz,ht⟩ := hw
    apply Eval_Fun
    intro u n hn
    rw [slr_parser_gen.pop]
    refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
      (Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (Aux.M7PartB.readVar hn ?_) (Eval_Val_NUM _ 0)) ?_ ?_)
    all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
    · intro h
      rw [if_pos h]
      refine Aux.M7PartB.consList (Aux.M7PartB.readVar hz ?_) (Aux.M7PartB.readVar ht ?_) ?_
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro h
      rw [if_neg h]
      refine Eval_Arrow _ _ _ _ _ _ (n-1)
        (Aux.M7PartB.callAt ih ?_ (Aux.M7PartB.readVar ht ?_))
        (Eval_NUM_SUB _ _ _ 1 n (Aux.M7PartB.readVar hn ?_) (Eval_Val_NUM _ 1)
          (by unfold PRECONDITION; omega))
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

end example_parser_gen

namespace Aux.M7PartB
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen std_prelude slr_parser_gen
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem listEqType {α : Type} {a : α → v → Prop} (ha : EqualityType a) :
    EqualityType (LIST_TYPE a) := by
  constructor
  · intro xs
    induction xs with
    | nil => intro u h; rw [LIST_TYPE] at h; rw [h]; simp [no_closures]
    | cons x xs ih =>
      rintro _ ⟨u,w,rfl,h,g⟩
      simp [no_closures, ha.1 x u h, ih w g]
  constructor
  · intro xs
    induction xs with
    | nil =>
      intro u ys w h
      rw [LIST_TYPE] at h
      obtain ⟨rfl, hw⟩ := h
      cases ys with
      | nil => rw [LIST_TYPE] at hw; simp [hw]
      | cons y ys => obtain ⟨_,_,rfl,_⟩ := hw; simp
    | cons x xs ih =>
      rintro _ ys w ⟨⟨u,z,rfl,h,g⟩,hw⟩
      cases ys with
      | nil => rw [LIST_TYPE] at hw; simp [hw]
      | cons y ys =>
        obtain ⟨t,r,rfl,i,j⟩ := hw
        simp [ha.2.1 _ _ _ _ ⟨h,i⟩, ih _ _ _ ⟨g,j⟩]
  intro xs
  induction xs with
  | nil =>
    intro u ys w h
    rw [LIST_TYPE] at h
    obtain ⟨rfl, hw⟩ := h
    cases ys with
    | nil => rw [LIST_TYPE] at hw; subst w; simp [types_match,ctor_same_type,same_type,types_match_list]
    | cons y ys => obtain ⟨_,_,rfl,_⟩ := hw; simp [types_match,ctor_same_type,same_type]
  | cons x xs ih =>
    rintro _ ys w ⟨⟨u,z,rfl,h,g⟩,hw⟩
    cases ys with
    | nil => rw [LIST_TYPE] at hw; subst w; simp [types_match,ctor_same_type,same_type]
    | cons y ys =>
      obtain ⟨t,r,rfl,i,j⟩ := hw
      simp [types_match,ctor_same_type,same_type,types_match_list,ha.2.2 _ _ _ _ ⟨h,i⟩,ih _ _ _ ⟨g,j⟩]

theorem symEqType : EqualityType SLR_PARSER_GEN_SYMBOL_TYPE := by
  have h := listEqType (@EqualityType_NUM_BOOL Unit Unit).2.2.2.2.1
  constructor
  · intro x u hu
    cases x <;> obtain ⟨w,rfl,hw⟩ := hu <;> simp [no_closures,h.1 _ _ hw]
  constructor
  · rintro x _ y _ ⟨hu,hv⟩
    cases x <;> cases y <;> obtain ⟨u,rfl,hu⟩ := hu <;> obtain ⟨w,rfl,hw⟩ := hv <;>
      simp [h.2.1 _ _ _ _ ⟨hu,hw⟩]
  rintro x _ y _ ⟨hu,hv⟩
  cases x <;> cases y <;> obtain ⟨u,rfl,hu⟩ := hu <;> obtain ⟨w,rfl,hw⟩ := hv <;>
    simp [types_match,ctor_same_type,same_type,types_match_list,h.2.2 _ _ _ _ ⟨hu,hw⟩]

theorem secondArrow {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by
  apply closure
  intro p w hw
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · apply hit
  intro u z hu hz
  exact readVar hz hit

theorem composeArrow {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b c) (Arrow (Arrow a b) (Arrow a c)) Function.comp o_1_v := by
  apply closure
  intro f u hu
  apply Eval_Fun
  intro z g hz
  apply Eval_Fun
  intro i x hi
  refine Eval_Arrow _ _ f _ _ _ (g x) (readVar hu ?_)
    (Eval_Arrow _ _ g _ _ _ x (readVar hz ?_) (readVar hi ?_))
  all_goals rw [← Aux.M6PartD.getEq]; rfl


open Aux.M5PartA (binary Regular eqApp ifBool letEval)

theorem isNilEval {α : Type} {a : α → v → Prop} {xs : List α} {env : sem_env v} {e d : exp}
    (h : Eval env e (LIST_TYPE a xs)) (g : Eval env d (LIST_TYPE a [])) :
    Eval env (App Equality [e,d]) (BOOL (xs = [])) := by
  apply binary h g (by simp [Regular])
  intro x y hx hy
  refine ⟨_,rfl,?_⟩
  intro rs ff
  rw [eqApp, show y = _ from hy]
  cases xs with
  | nil => rw [LIST_TYPE] at hx; subst x; simp [do_eq,do_eq_list, LENGTH]; rfl
  | cons u us => obtain ⟨_,_,rfl,_⟩ := hx; simp [do_eq,ctor_same_type,same_type]; rfl

theorem isNoneEval {α : Type} {a : α → v → Prop} {x : Option α} {env : sem_env v} {e d : exp}
    (h : Eval env e (OPTION_TYPE a x)) (g : Eval env d (OPTION_TYPE a none)) :
    Eval env (App Equality [e,d]) (BOOL (x = none)) := by
  apply binary h g (by simp [Regular])
  intro u y hu hy
  refine ⟨_,rfl,?_⟩
  intro rs ff
  rw [OPTION_TYPE] at hy
  rw [eqApp,hy]
  cases x with
  | none => rw [OPTION_TYPE] at hu; subst u; simp [do_eq,do_eq_list, LENGTH]; rfl
  | some z => obtain ⟨_,rfl,_⟩ := hu; simp [do_eq,ctor_same_type,same_type]; rfl

theorem noneEval {α : Type} (a : α → v → Prop) {env : sem_env v}
    (h : nsLookup env.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0)) :
    Eval env (Con (some (Short (mlit "None"))) []) (OPTION_TYPE a none) :=
  con0 h rfl

theorem someEval {α : Type} {a : α → v → Prop} {env : sem_env v} {e : exp} {x : α}
    (h : Eval env e (a x))
    (g : nsLookup env.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1)) :
    Eval env (Con (some (Short (mlit "Some"))) [e]) (OPTION_TYPE a (some x)) :=
  con1 h g fun u hu => ⟨u,rfl,hu⟩


theorem tsEval {env : sem_env v} {e : exp} {x : HOL.string}
    (h : Eval env e (LIST_TYPE CHAR x))
    (g : nsLookup env.c (Short (mlit "Ts")) = some (1,TypeStamp (mlit "Ts") 6 0)) :
    Eval env (Con (some (Short (mlit "Ts"))) [e]) (SLR_PARSER_GEN_SYMBOL_TYPE (.TS x)) :=
  con1 h g fun u hu => ⟨u,rfl,hu⟩

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- HOL4: PRECONDITION (parser_side v28 v26 v27) ⊢
  (Eq
   (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
      (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) v28 ⟶
 Eq
   (OPTION_TYPE
      (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ SLR_PARSER_GEN_SYMBOL_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
         (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ LIST_TYPE CHAR ⟶ LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))) v26 ⟶
 Eq (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) v27 ⟶ OPTION_TYPE (OPTION_TYPE SLR_PARSER_GEN_PTREE_TYPE)) parser parser_v -/
theorem parser_v_thm (v28 : (symbol × List item) × HOL.string × HOL.string)
    (v26 : Option ((List item → symbol → List item) × (List item → HOL.string → List rule)))
    (v27 : List symbol) :
    PRECONDITION (parser_side v28 v26 v27) →
    Arrow
      (ml_translator.Eq
        (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
          (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) v28)
      (Arrow
        (ml_translator.Eq
          (OPTION_TYPE
            (PAIR_TYPE
              (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
                (Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)))
              (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
                (Arrow (LIST_TYPE CHAR) (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))))) v26)
        (Arrow (ml_translator.Eq (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) v27)
          (OPTION_TYPE (OPTION_TYPE SLR_PARSER_GEN_PTREE_TYPE))))
      slr_parser_gen.parser parser_v := by
  intro h
  -- The universal condition also demands a nonempty state stack for [].
  obtain ⟨rem,itl,s,os,inp,he⟩ :=
    ((h _ _ rfl _ _ rfl).2 [] [] []).1
  simp at he

end example_parser_gen

namespace Aux.M7PartB
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen std_prelude slr_parser_gen
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Aux.M5PartA (ifBool letEval)

theorem buildtreeProof {α : Type} (a : α → v → Prop) (v2 : List (α × ptree)) (v3 : List symbol) :
    PRECONDITION (buildtree_side v2 v3) →
    Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v2)
      (Arrow (ml_translator.Eq (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) v3)
        (OPTION_TYPE (LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE))) buildTree buildtree_v := by
  intro h
  apply closure
  rintro _ u ⟨rfl,hu⟩
  apply Eval_Fun
  rintro w _ ⟨rfl,hw⟩
  let S := SLR_PARSER_GEN_SYMBOL_TYPE
  let T := SLR_PARSER_GEN_PTREE_TYPE
  let A := PAIR_TYPE a T
  let f : α × ptree → symbol := ptree2Sym ∘ Prod.snd
  let s := slr_parser_gen.take (LENGTH v3) (List.map f v2)
  rw [buildTree]
  refine letEval (Eval_Arrow _ _ _ _ _ _ (List.map f v2)
    (Eval_Arrow _ _ slr_parser_gen.take _ _ _ (LENGTH v3)
      (readVar (take_1_v_thm S _ _ h.2) ?_)
      (Eval_Eq _ _ _ _ (Eval_Arrow _ _ LENGTH _ _ _ v3 (readVar (lengthArrow S) ?_) (readVar hw ?_))))
    (Eval_Eq _ _ _ _ (Eval_Arrow _ _ _ _ _ _ v2
      (Eval_Arrow _ _ MAP _ _ _ f (readVar (mapAt A S v2) ?_)
        (Eval_Arrow _ _ _ _ _ _ Prod.snd
          (Eval_Arrow _ _ Function.comp _ _ _ ptree2Sym
            (readVar (composeArrow A T S) ?_) (readVar ptree2sym_v_thm ?_))
          (readVar (secondArrow a T) ?_)))
      (Eval_Eq _ _ _ _ (readVar hu ?_))))) ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  intro z hz
  refine ifBool (isNoneEval (readVar hz ?_) (noneEval _ ?_)) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  · intro e
    rw [if_pos e]
    exact noneEval _ (by rw [← Aux.M6PartD.getEq]; rfl)
  intro e
  rw [if_neg e]
  obtain ⟨hs,hg⟩ := h.1 e
  refine ifBool (Eval_Equality _ _ _ (LIST_TYPE S) v3 (THE s)
    ⟨readVar hw ?_, Eval_Arrow _ _ THE _ _ _ s (readVar (the_v_thm (LIST_TYPE S) s hs) ?_)
      (Eval_Eq _ _ _ s (readVar hz ?_))⟩ (listEqType symEqType)) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  · intro g
    rw [if_pos g]
    refine Eval_Arrow _ _ _ _ _ _ (List.map Prod.snd v2)
      (Eval_Arrow _ _ slr_parser_gen.take _ _ _ (LENGTH v3)
        (readVar (take_1_v_thm T _ _ (hg g)) ?_)
        (Eval_Eq _ _ _ _ (Eval_Arrow _ _ LENGTH _ _ _ v3 (readVar (lengthArrow S) ?_) (readVar hw ?_))))
      (Eval_Eq _ _ _ _ (Eval_Arrow _ _ _ _ _ _ v2
        (Eval_Arrow _ _ MAP _ _ _ Prod.snd (readVar (mapAt A T v2) ?_) (readVar (secondArrow a T) ?_))
        (Eval_Eq _ _ _ _ (readVar hu ?_))))
    all_goals rw [← Aux.M6PartD.getEq]; rfl
  intro g
  rw [if_neg g]
  exact noneEval _ (by rw [← Aux.M6PartD.getEq]; rfl)

theorem treeList {xs : List ptree} {w : v} (h : LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE xs w) :
    example_parser_gen.Aux.SLR_PARSER_GEN_PTREE_TYPE_list xs w := by
  induction xs generalizing w with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,j,rfl,hi,hj⟩ := h
    exact ⟨i,j,rfl,hi,ih hj⟩

theorem nodeEval {env : sem_env v} {e d : exp} {s : HOL.string} {ts : List ptree}
    (h : Eval env e (LIST_TYPE CHAR s)) (g : Eval env d (LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE ts))
    (l : nsLookup env.c (Short (mlit "Node")) = some (2,TypeStamp (mlit "Node") 8 1)) :
    Eval env (Con (some (Short (mlit "Node"))) [e,d]) (SLR_PARSER_GEN_PTREE_TYPE (.Node s ts)) :=
  con2 h g l fun u w hu hw => ⟨u,w,rfl,hu,treeList hw⟩

theorem addruleProof {α : Type} (a : α → v → Prop) (v4 : List (α × ptree)) (v5 : rule) :
    PRECONDITION (addrule_side v4 v5) →
    Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v4)
      (Arrow (ml_translator.Eq SLR_PARSER_GEN_RULE_TYPE v5)
        (OPTION_TYPE SLR_PARSER_GEN_PTREE_TYPE)) addRule addrule_v := by
  intro h
  cases v5 with
  | rule l r =>
    obtain ⟨ht,hb⟩ := h l r rfl
    apply closure
    rintro _ u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w _ ⟨rfl,hw⟩
    obtain ⟨i,j,rfl,hi,hj⟩ := hw
    have h0 : nsLookup (merge_env example_parser_gen_env_12 init_env).c (Short (mlit "Rule")) =
        some (2,TypeStamp (mlit "Rule") 7 0) := by rw [← Aux.M6PartD.getEq]; rfl
    apply casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    apply Exists.intro
    apply Exists.intro
    constructor
    · intro k
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
      rfl
    let S := SLR_PARSER_GEN_SYMBOL_TYPE
    let T := SLR_PARSER_GEN_PTREE_TYPE
    let x := buildTree v4 (REVERSE r)
    rw [addRule]
    refine letEval (Eval_Arrow _ _ _ _ _ _ (REVERSE r)
      (Eval_Arrow _ _ buildTree _ _ _ v4 (readVar (buildtreeProof a _ _ hb) ?_)
        (Eval_Eq _ _ _ _ (readVar hu ?_)))
      (Eval_Eq _ _ _ _ (Eval_Arrow _ _ REVERSE _ _ _ r (readVar (revArrow S) ?_) (readVar hj ?_)))) ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    intro z hz
    refine ifBool (isNoneEval (readVar hz ?_) (noneEval _ ?_)) ?_ ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    · intro e
      rw [if_pos e]
      exact noneEval _ (by rw [← Aux.M6PartD.getEq]; rfl)
    intro e
    rw [if_neg e]
    refine someEval (nodeEval (readVar hi ?_)
      (Eval_Arrow _ _ REVERSE _ _ _ (THE x) (readVar (revArrow T) ?_)
        (Eval_Arrow _ _ THE _ _ _ x (readVar (the_v_thm (LIST_TYPE T) x (ht e)) ?_)
          (Eval_Eq _ _ _ _ (readVar hz ?_)))) ?_) ?_
    all_goals rw [← Aux.M6PartD.getEq]; rfl

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- HOL4: (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_RULE_TYPE ⟶ BOOL) itemEqRuleList itemeqrulelist_v -/
end example_parser_gen

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen slr_parser_gen
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem findRule :
    Arrow SLR_PARSER_GEN_ITEM_TYPE (Arrow (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE) BOOL)
      findItemInRules finditeminrules_v := by
  apply closure
  rintro ⟨l,xs,ys⟩ w hw
  apply Eval_Fun
  intro z rs hr
  obtain ⟨u,t,rfl,hu,ht⟩ := hw
  have h0 : nsLookup (merge_env example_parser_gen_env_15 init_env).c (Short (mlit "Item")) =
      some (2,TypeStamp (mlit "Item") 9 0) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
  refine nested (w := Conv (some (TypeStamp (mlit "Item") 9 0)) [u,t])
    (readVar rfl (by repeat (first | apply hit | apply skip; · apply litNe; decide))) ?_
  intro st
  constructor
  · simp [MAP,can_pmatch_all,pmatch,pmatch_list,write,h0,same_type,same_ctor,LENGTH]
  apply Exists.intro
  apply Exists.intro
  constructor
  · intro clk
    simp +decide [evaluate.evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,litEq,
      pmatch,pmatch_list,write,h0,same_type,same_ctor,LENGTH]
    rfl
  refine pairMatch (readVar ht ?_) (by apply litNe; decide) ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro i j hi hj
  change LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE ys j at hj
  cases ys with
  | nil =>
    rw [LIST_TYPE] at hj
    subst j
    refine nilCase ?_ ?_ ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide))
    cases rs with
    | nil =>
      rw [LIST_TYPE] at hr
      subst z
      refine nilCase ?_ ?_ ?_ (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | cons r rs =>
      cases r
      obtain ⟨b,d,rfl,hb,hd⟩ := hr
      refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_ (Eval_Val_BOOL_T _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons y ys =>
    obtain ⟨b,d,rfl,hb,hd⟩ := hj
    refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_ (Eval_Val_BOOL_F _)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem hdArrow {α : Type} [Nonempty α] (a : α → v → Prop) (x : α) (xs : List α) :
    Arrow (ml_translator.Eq (LIST_TYPE a) (x::xs)) a HD ListProg.hd_v := by
  apply closure
  rintro _ w ⟨rfl,h⟩
  obtain ⟨u,z,rfl,hu,hz⟩ := h
  refine front (xs := z) hu ?_ ?_ ?_
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem itemeqrulelist_v_thm :
    Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE) (Arrow (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE) BOOL)
      itemEqRuleList itemeqrulelist_v := by
  apply unrestricted
  intro l
  induction l with
  | nil =>
    intro s
    apply recAt
    rintro w ⟨rfl,hw⟩
    rw [LIST_TYPE] at hw
    subst w
    apply Eval_Fun
    intro z rs hr
    cases rs <;> rw [itemEqRuleList] <;> refine nilCase ?_ ?_ ?_ (Eval_Val_BOOL_T _)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs ih =>
    intro s
    apply recAt
    rintro w ⟨rfl,hw⟩
    obtain ⟨u,t,rfl,hu,ht⟩ := hw
    apply Eval_Fun
    intro z rs hr
    refine consCase (x := u) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide))
    cases rs with
    | nil =>
      rw [LIST_TYPE] at hr
      subst z
      rw [itemEqRuleList]
      refine nilCase ?_ ?_ ?_ (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | cons r rs =>
      obtain ⟨i,j,rfl,hi,hj⟩ := hr
      rw [itemEqRuleList]
      refine consCase (x := i) (xs := j) ?_ ?_ (by apply litNe; decide) ?_
        (Aux.M5PartA.ifBool (Eval_Bool_Not _ _ _
          (Eval_NUM_EQ _ _ _ (LENGTH (x::xs)) (LENGTH (r::rs))
            (Eval_Arrow _ _ LENGTH _ _ _ (x::xs) (readVar (lengthArrow SLR_PARSER_GEN_ITEM_TYPE) ?_) (consList (readVar hu ?_) (readVar ht ?_) ?_))
            (Eval_Arrow _ _ LENGTH _ _ _ (r::rs) (readVar (lengthArrow SLR_PARSER_GEN_RULE_TYPE) ?_) (consList (readVar hi ?_) (readVar hj ?_) ?_))))
          ?_ ?_)
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide))
      · intro he
        rw [if_pos he]
        exact Eval_Val_BOOL_F _
      intro he
      rw [if_neg he]
      refine Aux.M5PartA.ifBool
        (Eval_Arrow _ _ _ _ _ _ (r::rs)
          (Eval_Arrow _ _ findItemInRules _ _ _ (HD (x::xs)) (readVar findRule ?_)
            (Eval_Arrow _ _ HD _ _ _ (x::xs) (readVar (hdArrow SLR_PARSER_GEN_ITEM_TYPE x xs) ?_)
              (Eval_Eq _ _ _ (x::xs) (consList (readVar hu ?_) (readVar ht ?_) ?_))))
          (consList (readVar hi ?_) (readVar hj ?_) ?_)) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide))
      · intro e
        rw [if_pos e]
        refine Eval_Arrow _ _ _ _ _ _ (r::rs)
          (Eval_Arrow _ _ itemEqRuleList _ _ _ xs (readVar ih ?_)
            (Eval_Eq _ _ _ xs (Eval_Arrow _ _ TL _ _ _ (x::xs)
              (readVar (tlArrow SLR_PARSER_GEN_ITEM_TYPE) ?_) (consList (readVar hu ?_) (readVar ht ?_) ?_))))
          (consList (readVar hi ?_) (readVar hj ?_) ?_)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide)
      · intro e
        rw [if_neg e]
        exact Eval_Val_BOOL_F _

/- HOL4: (SLR_PARSER_GEN_SYMBOL_TYPE ⟶ BOOL) isNonTmnlSym isnontmnlsym_v -/
theorem isnontmnlsym_v_thm :
    Arrow SLR_PARSER_GEN_SYMBOL_TYPE BOOL isNonTmnlSym isnontmnlsym_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env example_parser_gen_env_3 init_env).c (Short (mlit "Ts")) =
      some (1, TypeStamp (mlit "Ts") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env example_parser_gen_env_3 init_env).c (Short (mlit "Nts")) =
      some (1, TypeStamp (mlit "Nts") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | TS s =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_F _
  | NTS s =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_T _

/- HOL4: (b ⟶ a ⟶
 PAIR_TYPE a
   (PAIR_TYPE
      (LIST_TYPE
         (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
            SLR_PARSER_GEN_PTREE_TYPE)) (LIST_TYPE b))) init init_v -/
theorem init_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow b (Arrow a
      (PAIR_TYPE a
        (PAIR_TYPE
          (LIST_TYPE
            (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
              SLR_PARSER_GEN_PTREE_TYPE)) (LIST_TYPE b)))) slr_parser_gen.init init_v := by
  apply Aux.M7PartB.closure
  intro initial w hw
  apply Eval_Fun
  intro u x hx
  refine Aux.M7PartB.pair (Aux.M7PartB.readVar hx ?_)
    (Aux.M7PartB.pair (Aux.M7PartB.nilList _ ?_)
      (Aux.M7PartB.consList (Aux.M7PartB.readVar hw ?_) (Aux.M7PartB.nilList b ?_) ?_))
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ SLR_PARSER_GEN_SYMBOL_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
   (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ LIST_TYPE CHAR ⟶ LIST_TYPE SLR_PARSER_GEN_RULE_TYPE) ⟶
 LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ SLR_PARSER_GEN_SYMBOL_TYPE ⟶ SLR_PARSER_GEN_ACTION_TYPE) getState getstate_v -/
theorem getstate_v_thm :
    Arrow
      (PAIR_TYPE
        (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
          (Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)))
        (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
          (Arrow (LIST_TYPE CHAR) (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))))
      (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
        (Arrow SLR_PARSER_GEN_SYMBOL_TYPE SLR_PARSER_GEN_ACTION_TYPE)) getState getstate_v := by
  apply closure
  rintro ⟨sg,red⟩ w hw
  apply Eval_Fun
  intro vi itl hi
  apply Eval_Fun
  intro vs sym hs
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
  intro u t hu ht
  rw [getState]
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ sym
    (Eval_Arrow _ _ sg _ _ _ itl (readVar hu ?_) (readVar hi ?_)) (readVar hs ?_)) ?_
  iterate 3 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
  intro p hp
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ (sym2Str sym)
    (Eval_Arrow _ _ red _ _ _ itl (readVar ht ?_) (readVar hi ?_))
    (Eval_Arrow _ _ sym2Str _ _ _ sym (readVar sym2str_v_thm ?_) (readVar hs ?_))) ?_
  iterate 4 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
  intro q hq
  generalize sg itl sym = il at hp ⊢
  generalize red itl (sym2Str sym) = rl at hq ⊢
  cases il with
  | nil =>
    rw [LIST_TYPE] at hp
    subst p
    refine nilCase ?_ ?_ ?_ ?_
    iterate 3 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
    cases rl with
    | nil =>
      rw [LIST_TYPE] at hq
      subst q
      refine nilCase ?_ ?_ ?_ (con0 (t := TypeStamp (mlit "Na") 10 2) ?_ rfl)
      all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
    | cons y ys =>
      obtain ⟨i,j,eq,hi,hj⟩ := hq
      subst q
      have hq : LIST_TYPE SLR_PARSER_GEN_RULE_TYPE (y::ys)
          (Conv (some (TypeStamp (mlit "::") 1 1)) [i,j]) := ⟨_,_,rfl,hi,hj⟩
      simp only
      refine consCase (x := i) (xs := j) ?_ ?_ (by apply litNe; decide) ?_
        (Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (LENGTH (y::ys)) 1
          (Eval_Arrow _ _ LENGTH _ _ _ (y::ys)
            (readVar (lengthArrow SLR_PARSER_GEN_RULE_TYPE) ?_) (readVar hq ?_))
          (Eval_Val_NUM _ 1)) ?_ ?_)
      iterate 5 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
      · intro he
        rw [if_pos he]
        refine con1 (t := TypeStamp (mlit "Reduce") 10 0)
          (Eval_Arrow _ _ HD _ _ _ (y::ys) (readVar (hdArrow SLR_PARSER_GEN_RULE_TYPE y ys) ?_)
            (Eval_Eq _ _ _ (y::ys) (readVar hq ?_))) ?_ (fun _ g => ⟨_,rfl,g⟩)
        all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
      · intro he
        rw [if_neg he]
        refine con0 (t := TypeStamp (mlit "Na") 10 2) ?_ rfl
        all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
  | cons x xs =>
    obtain ⟨b,d,rfl,hb,hd⟩ := hp
    refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_ ?_
    iterate 3 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
    cases rl with
    | nil =>
      rw [LIST_TYPE] at hq
      subst q
      have hp : LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE (x::xs)
          (Conv (some (TypeStamp (mlit "::") 1 1)) [b,d]) := ⟨_,_,rfl,hb,hd⟩
      refine nilCase ?_ ?_ ?_ (con1 (t := TypeStamp (mlit "Goto") 10 1)
        (readVar hp ?_) ?_ (fun _ g => ⟨_,rfl,g⟩))
      all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
    | cons y ys =>
      obtain ⟨i,j,rfl,hy,hj⟩ := hq
      have hq : LIST_TYPE SLR_PARSER_GEN_RULE_TYPE (y::ys)
          (Conv (some (TypeStamp (mlit "::") 1 1)) [i,j]) := ⟨_,_,rfl,hy,hj⟩
      simp only
      refine consCase (x := i) (xs := j) ?_ ?_ (by apply litNe; decide) ?_
        (Aux.M5PartA.ifBool (Eval_Arrow _ _ _ _ _ _ (y::ys)
          (Eval_Arrow _ _ itemEqRuleList _ _ _ (x::xs) (readVar itemeqrulelist_v_thm ?_)
            (consList (readVar hb ?_) (readVar hd ?_) ?_))
          (consList (readVar hy ?_) (readVar hj ?_) ?_)) ?_ ?_)
      iterate 10 (solve | repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide))
      · intro he
        rw [if_pos he]
        refine con1 (t := TypeStamp (mlit "Reduce") 10 0)
          (Eval_Arrow _ _ HD _ _ _ (y::ys) (readVar (hdArrow SLR_PARSER_GEN_RULE_TYPE y ys) ?_)
            (Eval_Eq _ _ _ (y::ys) (readVar hq ?_))) ?_ (fun _ g => ⟨_,rfl,g⟩)
        all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)
      · intro he
        rw [if_neg he]
        refine con0 (t := TypeStamp (mlit "Na") 10 2) ?_ rfl
        all_goals repeat (first | apply skip; · apply litNe; decide | apply hit | apply inModule | apply nextModule; · apply litNe; decide)

/- HOL4: (SLR_PARSER_GEN_ITEM_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_RULE_TYPE ⟶ BOOL) findItemInRules finditeminrules_v -/
theorem finditeminrules_v_thm :
    Arrow SLR_PARSER_GEN_ITEM_TYPE (Arrow (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE) BOOL)
      findItemInRules finditeminrules_v := by
  exact findRule

/- HOL4: (PAIR_TYPE (LIST_TYPE CHAR) SLR_PARSER_GEN_SYMBOL_TYPE ⟶
 PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
   (PAIR_TYPE
      (LIST_TYPE
         (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
            SLR_PARSER_GEN_PTREE_TYPE)) a) ⟶ BOOL) exitCond exitcond_v -/
theorem exitcond_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CHAR) SLR_PARSER_GEN_SYMBOL_TYPE)
      (Arrow
        (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
          (PAIR_TYPE
            (LIST_TYPE
              (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
                SLR_PARSER_GEN_PTREE_TYPE)) a)) BOOL) exitCond exitcond_v := by
  apply closure
  rintro ⟨eof,old⟩ w hw
  apply Eval_Fun
  rintro z ⟨inp,stl,t⟩ hz
  refine pairMatch (readVar hw ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro u y hu hy
  refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro i j hi hj
  refine pairMatch (readVar hj ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro k l hk hl
  rw [exitCond, ← and_assoc]
  let S := SLR_PARSER_GEN_SYMBOL_TYPE
  let I := LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE
  let T := SLR_PARSER_GEN_PTREE_TYPE
  refine Eval_And _ _ _ True True _ _
    ⟨fun _ => Eval_And _ _ _ True True _ _
      ⟨fun _ => Eval_Bool_Not _ _ _ (isNilEval (readVar hk ?_) (nilList _ ?_)),
       fun _ => Eval_Equality _ _ _ (LIST_TYPE S) (stackSyms stl) [old]
         ⟨Eval_Arrow _ _ stackSyms _ _ _ stl (readVar (stacksyms_1_v_thm S I T) ?_) (readVar hk ?_),
          consList (readVar hy ?_) (nilList _ ?_) ?_⟩ (listEqType symEqType)⟩
      ⟨trivial,fun _ => trivial⟩,
     fun _ => Eval_Equality _ _ _ (LIST_TYPE S) inp [.TS eof]
       ⟨readVar hi ?_, consList (tsEval (readVar hu ?_) ?_) (nilList _ ?_) ?_⟩
       (listEqType symEqType)⟩ ⟨trivial,fun _ => trivial⟩
  all_goals rw [← Aux.M6PartD.getEq]; rfl

end example_parser_gen

namespace Aux.M7PartB
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen std_prelude slr_parser_gen
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Aux.M5PartA (ifBool letEval)
theorem noneCase {env : sem_env v} {Q : v → Prop} {e d : exp} {a : String} {id : «namespace».id modN varN}
    (hn : nsLookup env.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (hc : nsLookup env.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "None") 2 0)) []))
    (h : Eval env e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "None"))) [], e),
      (Pcon (some (Short (mlit "Some"))) [Pvar (mlit a)], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hn, same_type, same_ctor, LENGTH]
    have he : nsAppend (alist_to_ns ([] : List (varN × v))) env.v = env.v := by
      cases env.v <;> simp [nsAppend, alist_to_ns]
    rw [he]

theorem someCase {env : sem_env v} {Q : v → Prop} {x : v} {e d : exp} {a : String} {id : «namespace».id modN varN}
    (hn : nsLookup env.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (hc : nsLookup env.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Some") 2 1)) [x]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(mlit a,x)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "None"))) [], e),
      (Pcon (some (Short (mlit "Some"))) [Pvar (mlit a)], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]


theorem ntsEval {env : sem_env v} {e : exp} {x : HOL.string}
    (h : Eval env e (LIST_TYPE CHAR x))
    (g : nsLookup env.c (Short (mlit "Nts")) = some (1,TypeStamp (mlit "Nts") 6 1)) :
    Eval env (Con (some (Short (mlit "Nts"))) [e]) (SLR_PARSER_GEN_SYMBOL_TYPE (.NTS x)) :=
  con1 h g fun u hu => ⟨u,rfl,hu⟩

theorem doreduceProof {α β : Type} (a : α → v → Prop) (b : β → v → Prop)
    (v20 : (List α → symbol → List α) × β)
    (v0 : List symbol × List ((symbol × List α) × ptree) × List (symbol × List α)) (v21 : rule) :
    PRECONDITION (doreduce_side v20 v0 v21) →
    Arrow
      (ml_translator.Eq
        (PAIR_TYPE (Arrow (LIST_TYPE a) (Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))) b) v20)
      (Arrow
        (ml_translator.Eq
          (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
            (PAIR_TYPE
              (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))
                SLR_PARSER_GEN_PTREE_TYPE))
              (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))))) v0)
        (Arrow (ml_translator.Eq SLR_PARSER_GEN_RULE_TYPE v21)
          (OPTION_TYPE
            (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
              (PAIR_TYPE
                (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))
                  SLR_PARSER_GEN_PTREE_TYPE))
                (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))))))))
      slr_parser_gen.doReduce doreduce_v := by
  rintro ⟨⟨rem,itl,s,os,rst,sym,rfl⟩,h⟩
  let S := SLR_PARSER_GEN_SYMBOL_TYPE
  let T := SLR_PARSER_GEN_PTREE_TYPE
  let P := PAIR_TYPE S (LIST_TYPE a)
  let D := PAIR_TYPE P T
  let R := PAIR_TYPE (LIST_TYPE S) (PAIR_TYPE (LIST_TYPE D) (LIST_TYPE P))
  apply closure
  rintro _ m ⟨rfl,hm⟩
  apply Eval_Fun
  rintro z _ ⟨rfl,hz⟩
  apply Eval_Fun
  rintro r _ ⟨rfl,hr⟩
  refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro i j hi hj
  obtain ⟨u,w,rfl,hu,hw⟩ := hi
  refine consCase (x := u) (xs := w) ?_ ?_ (by apply litNe; decide) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  refine pairMatch (readVar hj ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro o k ho hk
  obtain ⟨p,t,rfl,hp,ht⟩ := hk
  refine consCase (x := p) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro x y hx hy
  rw [doReduce]
  refine ifBool (Eval_Arrow _ _ isNonTmnlSym _ _ _ sym (readVar isnontmnlsym_v_thm ?_) (readVar hu ?_)) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  · intro g
    rw [if_pos g]
    exact noneEval R (by rw [← Aux.M6PartD.getEq]; rfl)
  intro g
  rw [if_neg g]
  have ha := (((h _ _ rfl sym rst).2 rfl _ _ rfl (s,itl) rem).2 rfl s itl ⟨rfl,g⟩)
  refine letEval (Eval_Arrow _ _ ruleLhs _ _ _ v21 (readVar rulelhs_v_thm ?_) (readVar hr ?_)) ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  intro l hl
  refine letEval (Eval_Arrow _ _ ruleRhs _ _ _ v21 (readVar rulerhs_v_thm ?_) (readVar hr ?_)) ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  intro d hd
  refine letEval (Eval_Arrow _ _ _ _ _ _ v21
    (Eval_Arrow _ _ addRule _ _ _ os (readVar (addruleProof P os v21 ha) ?_)
      (Eval_Eq _ _ _ _ (readVar ho ?_))) (Eval_Eq _ _ _ _ (readVar hr ?_))) ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  intro c hc
  dsimp only
  generalize addRule os v21 = tree at hc ⊢
  cases tree with
  | none =>
    rw [OPTION_TYPE] at hc
    subst c
    refine noneCase ?_ ?_ ?_ (noneEval R ?_)
    all_goals rw [← Aux.M6PartD.getEq]; rfl
  | some tree =>
    obtain ⟨v6,rfl,h6⟩ := hc
    refine someCase (x := v6) ?_ ?_ ?_ ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    let n := LENGTH (ruleRhs v21)
    refine letEval (Eval_Arrow _ _ _ _ _ _ n
      (Eval_Arrow _ _ slr_parser_gen.pop _ _ _ os (readVar (pop_v_thm D) ?_) (readVar ho ?_))
      (Eval_Arrow _ _ LENGTH _ _ _ (ruleRhs v21) (readVar (lengthArrow S) ?_) (readVar hd ?_))) ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    intro v5 h5
    refine letEval (Eval_Arrow _ _ _ _ _ _ n
      (Eval_Arrow _ _ slr_parser_gen.pop _ _ _ ((s,itl)::rem) (readVar (pop_v_thm P) ?_)
        (consList (pair (readVar hx ?_) (readVar hy ?_)) (readVar ht ?_) ?_))
      (Eval_Arrow _ _ LENGTH _ _ _ (ruleRhs v21) (readVar (lengthArrow S) ?_) (readVar hd ?_))) ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    intro v4 h4
    dsimp only
    unfold n at h4
    generalize slr_parser_gen.pop ((s,itl)::rem) (LENGTH (ruleRhs v21)) = stk at h4 ⊢
    refine ifBool (isNilEval (readVar h4 ?_) (nilList _ ?_)) ?_ ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    · intro eq
      rw [if_pos eq]
      exact noneEval R (by rw [← Aux.M6PartD.getEq]; rfl)
    intro ne
    rw [if_neg ne]
    cases stk with
    | nil => exact (ne rfl).elim
    | cons top tail =>
      refine letEval (Eval_Arrow _ _ Prod.snd _ _ _ (HD (top::tail))
        (readVar (secondArrow S (LIST_TYPE a)) ?_)
        (Eval_Arrow _ _ HD _ _ _ (top::tail) (readVar (hdArrow P top tail) ?_)
          (Eval_Eq _ _ _ _ (readVar h4 ?_)))) ?_
      all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
      intro v3 h3
      let ns := symbol.NTS (ruleLhs v21)
      let nx := v20.1 (HD (top::tail)).2 ns
      refine letEval (Eval_Arrow _ _ _ _ _ _ ns
        (Eval_Arrow _ _ v20.1 _ _ _ (HD (top::tail)).2
          (Eval_Arrow _ _ Prod.fst _ _ _ v20
            (readVar (firstArrow (Arrow (LIST_TYPE a) (Arrow S (LIST_TYPE a))) b) ?_) (readVar hm ?_))
          (readVar h3 ?_)) (ntsEval (readVar hl ?_) ?_)) ?_
      all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
      intro v2 h2
      refine ifBool (isNilEval (readVar h2 ?_) (nilList _ ?_)) ?_ ?_
      all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
      · intro eq
        rw [if_pos eq]
        exact noneEval R (by rw [← Aux.M6PartD.getEq]; rfl)
      intro hn
      rw [if_neg hn]
      refine letEval (pair (ntsEval (readVar hl ?_) ?_) (readVar h2 ?_)) ?_
      all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
      intro v1 h1
      refine someEval (pair (consList (readVar hu ?_) (readVar hw ?_) ?_)
        (pair (Eval_ListAppend _ _ _ D [((ns,nx),tree)] (slr_parser_gen.pop os n)
          (consList (pair (readVar h1 ?_) (readVar h6 ?_)) (nilList _ ?_) ?_) (readVar h5 ?_))
          (Eval_Arrow _ _ _ _ _ _ (ns,nx)
            (Eval_Arrow _ _ slr_parser_gen.push _ _ _ (top::tail) (readVar (push_v_thm P) ?_)
              (readVar h4 ?_)) (readVar h1 ?_)))) ?_
      all_goals rw [← Aux.M6PartD.getEq]; rfl

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- HOL4: EqualityType a, PRECONDITION (doreduce_side v20 v v21) ⊢
  (Eq (PAIR_TYPE (LIST_TYPE a ⟶ SLR_PARSER_GEN_SYMBOL_TYPE ⟶ LIST_TYPE a) b) v20 ⟶
 Eq
   (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
      (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a)) SLR_PARSER_GEN_PTREE_TYPE))
         (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))))) v ⟶ Eq SLR_PARSER_GEN_RULE_TYPE v21 ⟶
 OPTION_TYPE
   (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
      (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a)) SLR_PARSER_GEN_PTREE_TYPE))
         (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a)))))) doReduce doreduce_v -/
theorem doreduce_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop)
    (v20 : (List α → symbol → List α) × β)
    (v0 : List symbol × List ((symbol × List α) × ptree) × List (symbol × List α)) (v21 : rule) :
    EqualityType a →
    PRECONDITION (doreduce_side v20 v0 v21) →
    Arrow
      (ml_translator.Eq
        (PAIR_TYPE (Arrow (LIST_TYPE a) (Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))) b) v20)
      (Arrow
        (ml_translator.Eq
          (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
            (PAIR_TYPE
              (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))
                SLR_PARSER_GEN_PTREE_TYPE))
              (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))))) v0)
        (Arrow (ml_translator.Eq SLR_PARSER_GEN_RULE_TYPE v21)
          (OPTION_TYPE
            (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
              (PAIR_TYPE
                (LIST_TYPE (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))
                  SLR_PARSER_GEN_PTREE_TYPE))
                (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE a))))))))
      slr_parser_gen.doReduce doreduce_v := by
  intro _
  exact doreduceProof a b v20 v0 v21

/- HOL4: PRECONDITION (buildtree_side v2 v3) ⊢
  (Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v2 ⟶ Eq (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) v3 ⟶
 OPTION_TYPE (LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE)) buildTree buildtree_v -/
theorem buildtree_v_thm {α : Type} (a : α → v → Prop) (v2 : List (α × ptree)) (v3 : List symbol) :
    PRECONDITION (buildtree_side v2 v3) →
    Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v2)
      (Arrow (ml_translator.Eq (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE) v3)
        (OPTION_TYPE (LIST_TYPE SLR_PARSER_GEN_PTREE_TYPE))) buildTree buildtree_v := by
  exact buildtreeProof a v2 v3

/- HOL4: PRECONDITION (addrule_side v4 v5) ⊢
  (Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v4 ⟶ Eq SLR_PARSER_GEN_RULE_TYPE v5 ⟶
 OPTION_TYPE SLR_PARSER_GEN_PTREE_TYPE) addRule addrule_v -/
theorem addrule_v_thm {α : Type} (a : α → v → Prop) (v4 : List (α × ptree)) (v5 : rule) :
    PRECONDITION (addrule_side v4 v5) →
    Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE a SLR_PARSER_GEN_PTREE_TYPE)) v4)
      (Arrow (ml_translator.Eq SLR_PARSER_GEN_RULE_TYPE v5)
        (OPTION_TYPE SLR_PARSER_GEN_PTREE_TYPE)) addRule addrule_v := by
  exact addruleProof a v4 v5

end example_parser_gen

namespace Aux.M7PartB
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog example_parser_gen std_prelude slr_parser_gen
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Aux.M5PartA (ifBool letEval)
theorem reduceCase {env : sem_env v} {Q : v → Prop} {e d f : exp}
    {x : v} {a b : String} {id : «namespace».id modN varN}
    (hr : nsLookup env.c (Short (mlit "Reduce")) = some (1,TypeStamp (mlit "Reduce") 10 0))
    (hg : nsLookup env.c (Short (mlit "Goto")) = some (1,TypeStamp (mlit "Goto") 10 1))
    (hn : nsLookup env.c (Short (mlit "Na")) = some (0,TypeStamp (mlit "Na") 10 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Reduce") 10 0)) [x]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(mlit a,x)]) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Reduce"))) [Pvar (mlit a)], e),
      (Pcon (some (Short (mlit "Goto"))) [Pvar (mlit b)], d),
      (Pcon (some (Short (mlit "Na"))) [], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hr, hg, hn, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hr, same_type, same_ctor, LENGTH]

theorem gotoCase {env : sem_env v} {Q : v → Prop} {e d f : exp}
    {x : v} {a b : String} {id : «namespace».id modN varN}
    (hr : nsLookup env.c (Short (mlit "Reduce")) = some (1,TypeStamp (mlit "Reduce") 10 0))
    (hg : nsLookup env.c (Short (mlit "Goto")) = some (1,TypeStamp (mlit "Goto") 10 1))
    (hn : nsLookup env.c (Short (mlit "Na")) = some (0,TypeStamp (mlit "Na") 10 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Goto") 10 1)) [x]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(mlit b,x)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Reduce"))) [Pvar (mlit a)], e),
      (Pcon (some (Short (mlit "Goto"))) [Pvar (mlit b)], d),
      (Pcon (some (Short (mlit "Na"))) [], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hr, hg, hn, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hr, hg, same_type, same_ctor, LENGTH]

theorem naCase {env : sem_env v} {Q : v → Prop} {e d f : exp}
    {a b : String} {id : «namespace».id modN varN}
    (hr : nsLookup env.c (Short (mlit "Reduce")) = some (1,TypeStamp (mlit "Reduce") 10 0))
    (hg : nsLookup env.c (Short (mlit "Goto")) = some (1,TypeStamp (mlit "Goto") 10 1))
    (hn : nsLookup env.c (Short (mlit "Na")) = some (0,TypeStamp (mlit "Na") 10 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Na") 10 2)) []))
    (h : Eval env f Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Reduce"))) [Pvar (mlit a)], e),
      (Pcon (some (Short (mlit "Goto"))) [Pvar (mlit b)], d),
      (Pcon (some (Short (mlit "Na"))) [], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hr, hg, hn, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hr, hg, hn, same_type, same_ctor, LENGTH]
    have he : nsAppend (alist_to_ns ([] : List (varN × v))) env.v = env.v := by
      cases env.v <;> simp [nsAppend, alist_to_ns]
    rw [he]

theorem leafEval {env : sem_env v} {e : exp} {x : HOL.string}
    (h : Eval env e (LIST_TYPE CHAR x))
    (g : nsLookup env.c (Short (mlit "Leaf")) = some (1,TypeStamp (mlit "Leaf") 8 0)) :
    Eval env (Con (some (Short (mlit "Leaf"))) [e]) (SLR_PARSER_GEN_PTREE_TYPE (.Leaf x)) :=
  con1 h g fun u hu => ⟨u,rfl,hu⟩

end Aux.M7PartB

namespace example_parser_gen
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open std_prelude slr_parser_gen
open ListProg (ListProg_env_81)
variable {α β φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Aux.M5PartA (ifBool letEval)
set_option maxHeartbeats 8000000

/- HOL4: PRECONDITION (parse_side v20 v) ⊢
  (Eq
   (OPTION_TYPE
      (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ SLR_PARSER_GEN_SYMBOL_TYPE ⟶ LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
         (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE ⟶ LIST_TYPE CHAR ⟶ LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))) v20 ⟶
 Eq
   (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
      (PAIR_TYPE
         (LIST_TYPE
            (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
               SLR_PARSER_GEN_PTREE_TYPE))
         (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))))) v ⟶
 OPTION_TYPE
   (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
      (PAIR_TYPE
         (LIST_TYPE
            (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
               SLR_PARSER_GEN_PTREE_TYPE))
         (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)))))) parse parse_v -/
theorem parse_v_thm
    (v20 : Option ((List item → symbol → List item) × (List item → HOL.string → List rule)))
    (v0 : List symbol × List ((symbol × List item) × ptree) × List (symbol × List item)) :
    PRECONDITION (parse_side v20 v0) →
    Arrow
      (ml_translator.Eq
        (OPTION_TYPE
          (PAIR_TYPE
            (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
              (Arrow SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)))
            (Arrow (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)
              (Arrow (LIST_TYPE CHAR) (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))))) v20)
      (Arrow
        (ml_translator.Eq
          (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
            (PAIR_TYPE
              (LIST_TYPE
                (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
                  SLR_PARSER_GEN_PTREE_TYPE))
              (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))))) v0)
        (OPTION_TYPE
          (PAIR_TYPE (LIST_TYPE SLR_PARSER_GEN_SYMBOL_TYPE)
            (PAIR_TYPE
              (LIST_TYPE
                (PAIR_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE))
                  SLR_PARSER_GEN_PTREE_TYPE))
              (LIST_TYPE (PAIR_TYPE SLR_PARSER_GEN_SYMBOL_TYPE (LIST_TYPE SLR_PARSER_GEN_ITEM_TYPE)))))))
      slr_parser_gen.parse parse_v := by
  rintro ⟨⟨rem,itl,s,os,inp,rfl⟩,h⟩
  let S := SLR_PARSER_GEN_SYMBOL_TYPE
  let T := SLR_PARSER_GEN_PTREE_TYPE
  let I := SLR_PARSER_GEN_ITEM_TYPE
  let P := PAIR_TYPE S (LIST_TYPE I)
  let D := PAIR_TYPE P T
  let R := PAIR_TYPE (LIST_TYPE S) (PAIR_TYPE (LIST_TYPE D) (LIST_TYPE P))
  let B := Arrow (LIST_TYPE I) (Arrow (LIST_TYPE CHAR) (LIST_TYPE SLR_PARSER_GEN_RULE_TYPE))
  apply closure
  rintro _ u ⟨rfl,hu⟩
  apply Eval_Fun
  rintro z _ ⟨rfl,hz⟩
  refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro i j hi hj
  refine pairMatch (readVar hj ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro o k ho hk
  obtain ⟨p,t,rfl,hp,ht⟩ := hk
  refine consCase (x := p) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
  all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · rw [← Aux.M6PartD.getEq]; rfl
  intro x y hx hy
  cases v20 with
  | none =>
    rw [slr_parser_gen.parse.eq_1]
    rw [OPTION_TYPE] at hu
    subst u
    refine noneCase ?_ ?_ ?_ (noneEval R ?_)
    all_goals rw [← Aux.M6PartD.getEq]; rfl
  | some m =>
    obtain ⟨v11,rfl,hm⟩ := hu
    refine someCase (x := v11) ?_ ?_ ?_ ?_
    all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
    cases inp with
    | nil =>
      rw [slr_parser_gen.parse.eq_2]
      rw [LIST_TYPE] at hi
      subst i
      refine nilCase ?_ ?_ ?_ (noneEval R ?_)
      all_goals rw [← Aux.M6PartD.getEq]; rfl
    | cons e es =>
      obtain ⟨a,b,rfl,he,hb⟩ := hi
      refine consCase (x := a) (xs := b) ?_ ?_ (by apply litNe; decide) ?_ ?_
      all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
      have hs := (h _ _ rfl _ _ rfl (s,itl) rem).2 rfl s itl rfl m rfl e es rfl
      cases es with
      | nil =>
        rw [slr_parser_gen.parse.eq_3]
        rw [LIST_TYPE] at hb
        subst b
        refine nilCase ?_ ?_ ?_ ?_
        all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
        refine letEval (Eval_Arrow _ _ _ _ _ _ e
          (Eval_Arrow _ _ _ _ _ _ itl
            (Eval_Arrow _ _ getState _ _ _ m (readVar getstate_v_thm ?_) (readVar hm ?_))
            (readVar hy ?_)) (readVar he ?_)) ?_
        all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
        intro ac hac
        generalize eq : getState m itl e = act at hac ⊢
        cases act with
        | NA =>
          rw [SLR_PARSER_GEN_ACTION_TYPE] at hac
          subst ac
          refine naCase ?_ ?_ ?_ ?_ (noneEval R ?_)
          all_goals rw [← Aux.M6PartD.getEq]; rfl
        | REDUCE ru =>
          obtain ⟨r,rfl,hr⟩ := hac
          have ha := (hs e []).1 rfl ru eq
          let st := ([e], os, (s,itl)::rem)
          refine reduceCase (x := r) ?_ ?_ ?_ ?_
            (Eval_Arrow _ _ _ _ _ _ ru
              (Eval_Arrow _ _ _ _ _ _ st
                (Eval_Arrow _ _ slr_parser_gen.doReduce _ _ _ m
                  (readVar (doreduceProof I B m st ru ha) ?_)
                  (Eval_Eq _ _ _ _ (readVar hm ?_)))
                (Eval_Eq _ _ _ _ (pair (consList (readVar he ?_)
                  (nilList _ ?_) ?_) (pair (readVar ho ?_)
                  (consList (pair (readVar hx ?_) (readVar hy ?_)) (readVar ht ?_) ?_)))))
              (Eval_Eq _ _ _ _ (readVar hr ?_)))
          all_goals rw [← Aux.M6PartD.getEq]; rfl
        | GOTO st =>
          obtain ⟨q2,rfl,hq⟩ := hac
          refine gotoCase (x := q2) ?_ ?_ ?_ ?_ (noneEval R ?_)
          all_goals rw [← Aux.M6PartD.getEq]; rfl
      | cons f fs =>
        rw [slr_parser_gen.parse.eq_4]
        obtain ⟨q,w,rfl,hf,hfs⟩ := hb
        refine consCase (x := q) (xs := w) ?_ ?_ (by apply litNe; decide) ?_ ?_
        all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
        refine letEval (Eval_Arrow _ _ _ _ _ _ e
          (Eval_Arrow _ _ _ _ _ _ itl
            (Eval_Arrow _ _ getState _ _ _ m (readVar getstate_v_thm ?_) (readVar hm ?_))
            (readVar hy ?_)) (readVar he ?_)) ?_
        all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
        intro ac hac
        generalize eq : getState m itl e = act at hac ⊢
        cases act with
        | NA =>
          rw [SLR_PARSER_GEN_ACTION_TYPE] at hac
          subst ac
          refine naCase ?_ ?_ ?_ ?_ (noneEval R ?_)
          all_goals rw [← Aux.M6PartD.getEq]; rfl
        | REDUCE ru =>
          obtain ⟨r,rfl,hr⟩ := hac
          have ha := (hs f fs).2 rfl ru eq
          let st := (e::f::fs, os, (s,itl)::rem)
          refine reduceCase (x := r) ?_ ?_ ?_ ?_
            (Eval_Arrow _ _ _ _ _ _ ru
              (Eval_Arrow _ _ _ _ _ _ st
                (Eval_Arrow _ _ slr_parser_gen.doReduce _ _ _ m
                  (readVar (doreduceProof I B m st ru ha) ?_)
                  (Eval_Eq _ _ _ _ (readVar hm ?_)))
                (Eval_Eq _ _ _ _ (pair (consList (readVar he ?_)
                  (consList (readVar hf ?_) (readVar hfs ?_) ?_) ?_) (pair (readVar ho ?_)
                  (consList (pair (readVar hx ?_) (readVar hy ?_)) (readVar ht ?_) ?_)))))
              (Eval_Eq _ _ _ _ (readVar hr ?_)))
          all_goals rw [← Aux.M6PartD.getEq]; rfl
        | GOTO st =>
          obtain ⟨q2,rfl,hq⟩ := hac
          dsimp only
          refine gotoCase (x := q2) ?_ ?_ ?_ ?_ (ifBool
            (Eval_Arrow _ _ isNonTmnlSym _ _ _ e (readVar isnontmnlsym_v_thm ?_) (readVar he ?_)) ?_ ?_)
          all_goals try (rw [← Aux.M6PartD.getEq]; rfl)
          · intro g
            rw [if_pos g]
            exact noneEval R (by rw [← Aux.M6PartD.getEq]; rfl)
          intro g
          rw [if_neg g]
          refine someEval (pair (consList (readVar hf ?_) (readVar hfs ?_) ?_)
            (pair (consList (pair (pair (readVar he ?_) (readVar hq ?_))
              (leafEval (Eval_Arrow _ _ sym2Str _ _ _ e (readVar sym2str_v_thm ?_) (readVar he ?_)) ?_))
              (readVar ho ?_) ?_)
              (Eval_Arrow _ _ _ _ _ _ (e,st)
                (Eval_Arrow _ _ slr_parser_gen.push _ _ _ ((s,itl)::rem) (readVar (push_v_thm P) ?_)
                  (consList (pair (readVar hx ?_) (readVar hy ?_)) (readVar ht ?_) ?_))
                (pair (readVar he ?_) (readVar hq ?_))))) ?_
          all_goals rw [← Aux.M6PartD.getEq]; rfl

end example_parser_gen

