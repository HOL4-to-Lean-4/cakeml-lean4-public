import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Prover.CandleKernelProg
import CakeML.Candle.Prover.CandleProg
import CakeML.Candle.Prover.Compute.ComputeExec
import CakeML.Candle.Prover.Compute.ComputeSyntax
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace candle_kernelProg
open HOL
open compute_exec (Const Monop ce)
open compute_syntax (Fst Ispair Pair Snd Uop binop compute_exp uop)
open ml_translator (Arrow LIST_TYPE NUM STRING_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp stamp v)

/- HOL4: (∀v. COMPUTE_SYNTAX_UOP_TYPE Fst v ⇔ v = Conv (SOME (TypeStamp «Fst» 45 0)) []) ∧
  (∀v. COMPUTE_SYNTAX_UOP_TYPE Snd v ⇔ v = Conv (SOME (TypeStamp «Snd» 45 1)) []) ∧
  ∀v. COMPUTE_SYNTAX_UOP_TYPE Ispair v ⇔ v = Conv (SOME (TypeStamp «Ispair» 45 2)) [] -/
def COMPUTE_SYNTAX_UOP_TYPE : uop → semanticPrimitives.v → Prop
  | Fst, v => v = Conv (some (TypeStamp (implode (lit "Fst")) 45 0)) []
  | Snd, v => v = Conv (some (TypeStamp (implode (lit "Snd")) 45 1)) []
  | Ispair, v => v = Conv (some (TypeStamp (implode (lit "Ispair")) 45 2)) []

/- HOL4: (∀v. COMPUTE_SYNTAX_BINOP_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add» 46 0)) []) ∧
  (∀v. COMPUTE_SYNTAX_BINOP_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub» 46 1)) []) ∧
  (∀v. COMPUTE_SYNTAX_BINOP_TYPE Mul v ⇔ v = Conv (SOME (TypeStamp «Mul» 46 2)) []) ∧
  (∀v. COMPUTE_SYNTAX_BINOP_TYPE Div v ⇔ v = Conv (SOME (TypeStamp «Div_1» 46 3)) []) ∧
  (∀v. COMPUTE_SYNTAX_BINOP_TYPE Mod v ⇔ v = Conv (SOME (TypeStamp «Mod» 46 4)) []) ∧
  (∀v. COMPUTE_SYNTAX_BINOP_TYPE Less v ⇔ v = Conv (SOME (TypeStamp «Less_1» 46 5)) []) ∧
  ∀v. COMPUTE_SYNTAX_BINOP_TYPE Eq v ⇔ v = Conv (SOME (TypeStamp «Eq» 46 6)) [] -/
def COMPUTE_SYNTAX_BINOP_TYPE : binop → semanticPrimitives.v → Prop
  | compute_syntax.Add, v => v = Conv (some (TypeStamp (implode (lit "Add")) 46 0)) []
  | compute_syntax.Sub, v => v = Conv (some (TypeStamp (implode (lit "Sub")) 46 1)) []
  | compute_syntax.Mul, v => v = Conv (some (TypeStamp (implode (lit "Mul")) 46 2)) []
  | compute_syntax.Div, v => v = Conv (some (TypeStamp (implode (lit "Div_1")) 46 3)) []
  | compute_syntax.Mod, v => v = Conv (some (TypeStamp (implode (lit "Mod")) 46 4)) []
  | compute_syntax.Less, v => v = Conv (some (TypeStamp (implode (lit "Less_1")) 46 5)) []
  | compute_syntax.Eq, v => v = Conv (some (TypeStamp (implode (lit "Eq")) 46 6)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Pair x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Pair» 47 0)) [v8_1; v8_2] ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_2_x1_1_ v8_1 ∧
       COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_1_x1_2_ v8_2) ∧
  (∀x_3_x2_1_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Num x_3_x2_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Num» 47 1)) [v7_1] ∧ NUM x_3_x2_1_ v7_1) ∧
  (∀x_4_x3_1_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Var x_4_x3_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Var_1» 47 2)) [v6_1] ∧ STRING_TYPE x_4_x3_1_ v6_1) ∧
  (∀x_6_x4_1_ x_5_x4_2_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (App x_6_x4_1_ x_5_x4_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «App» 47 3)) [v5_1; v5_2] ∧ STRING_TYPE x_6_x4_1_ v5_1 ∧
       LIST_TYPE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_5_x4_2_ v5_2) ∧
  (∀x_9_x5_1_ x_8_x5_2_ x_7_x5_3_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (If x_9_x5_1_ x_8_x5_2_ x_7_x5_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «If» 47 4)) [v4_1; v4_2; v4_3] ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_9_x5_1_ v4_1 ∧
       COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_8_x5_2_ v4_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_7_x5_3_ v4_3) ∧
  (∀x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Let x_12_x6_1_ x_11_x6_2_ x_10_x6_3_) v ⇔
     ∃v3_1 v3_2 v3_3.
       v = Conv (SOME (TypeStamp «Let» 47 5)) [v3_1; v3_2; v3_3] ∧ STRING_TYPE x_12_x6_1_ v3_1 ∧
       COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_11_x6_2_ v3_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_10_x6_3_ v3_3) ∧
  (∀x_14_x7_1_ x_13_x7_2_ v.
     COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Uop x_14_x7_1_ x_13_x7_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Uop» 47 6)) [v2_1; v2_2] ∧ COMPUTE_SYNTAX_UOP_TYPE x_14_x7_1_ v2_1 ∧
       COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_13_x7_2_ v2_2) ∧
  ∀x_17_x8_1_ x_16_x8_2_ x_15_x8_3_ v.
    COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (Binop x_17_x8_1_ x_16_x8_2_ x_15_x8_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Binop» 47 7)) [v1_1; v1_2; v1_3] ∧ COMPUTE_SYNTAX_BINOP_TYPE x_17_x8_1_ v1_1 ∧
      COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_16_x8_2_ v1_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_15_x8_3_ v1_3 -/
def COMPUTE_SYNTAX_COMPUTE_EXP_TYPE : compute_exp → semanticPrimitives.v → Prop
  | Pair x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Pair")) 47 0)) [v8_1, v8_2] ∧
        COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_2_x1_1_ v8_1 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_1_x1_2_ v8_2
  | compute_syntax.Num x_3_x2_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Num")) 47 1)) [v7_1] ∧ NUM x_3_x2_1_ v7_1
  | compute_syntax.Var x_4_x3_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Var_1")) 47 2)) [v6_1] ∧ STRING_TYPE x_4_x3_1_ v6_1
  | compute_syntax.App x_6_x4_1_ x_5_x4_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "App")) 47 3)) [v5_1, v5_2] ∧
        STRING_TYPE x_6_x4_1_ v5_1 ∧ LIST_TYPE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_5_x4_2_ v5_2
  | compute_syntax.If x_9_x5_1_ x_8_x5_2_ x_7_x5_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "If")) 47 4)) [v4_1, v4_2, v4_3] ∧
        COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_9_x5_1_ v4_1 ∧
          COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_8_x5_2_ v4_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_7_x5_3_ v4_3
  | compute_syntax.Let x_12_x6_1_ x_11_x6_2_ x_10_x6_3_, v =>
    ∃ v3_1 v3_2 v3_3,
      v = Conv (some (TypeStamp (implode (lit "Let")) 47 5)) [v3_1, v3_2, v3_3] ∧
        STRING_TYPE x_12_x6_1_ v3_1 ∧
          COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_11_x6_2_ v3_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_10_x6_3_ v3_3
  | Uop x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Uop")) 47 6)) [v2_1, v2_2] ∧
        COMPUTE_SYNTAX_UOP_TYPE x_14_x7_1_ v2_1 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_13_x7_2_ v2_2
  | compute_syntax.Binop x_17_x8_1_ x_16_x8_2_ x_15_x8_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Binop")) 47 7)) [v1_1, v1_2, v1_3] ∧
        COMPUTE_SYNTAX_BINOP_TYPE x_17_x8_1_ v1_1 ∧
          COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_16_x8_2_ v1_2 ∧ COMPUTE_SYNTAX_COMPUTE_EXP_TYPE x_15_x8_3_ v1_3

/- HOL4: (∀x_1_x1_1_ v.
     COMPUTE_EXEC_CE_TYPE (Const x_1_x1_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Const_1» 49 0)) [v7_1] ∧ NUM x_1_x1_1_ v7_1) ∧
  (∀x_2_x2_1_ v.
     COMPUTE_EXEC_CE_TYPE (Var x_2_x2_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Var_2» 49 1)) [v6_1] ∧ NUM x_2_x2_1_ v6_1) ∧
  (∀x_4_x3_1_ x_3_x3_2_ v.
     COMPUTE_EXEC_CE_TYPE (Monop x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Monop» 49 2)) [v5_1; v5_2] ∧
       (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) x_4_x3_1_ v5_1 ∧ COMPUTE_EXEC_CE_TYPE x_3_x3_2_ v5_2) ∧
  (∀x_7_x4_1_ x_6_x4_2_ x_5_x4_3_ v.
     COMPUTE_EXEC_CE_TYPE (Binop x_7_x4_1_ x_6_x4_2_ x_5_x4_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «Binop_1» 49 3)) [v4_1; v4_2; v4_3] ∧
       (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) x_7_x4_1_ v4_1 ∧
       COMPUTE_EXEC_CE_TYPE x_6_x4_2_ v4_2 ∧ COMPUTE_EXEC_CE_TYPE x_5_x4_3_ v4_3) ∧
  (∀x_9_x5_1_ x_8_x5_2_ v.
     COMPUTE_EXEC_CE_TYPE (App x_9_x5_1_ x_8_x5_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «App_1» 49 4)) [v3_1; v3_2] ∧ NUM x_9_x5_1_ v3_1 ∧
       LIST_TYPE COMPUTE_EXEC_CE_TYPE x_8_x5_2_ v3_2) ∧
  (∀x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ v.
     COMPUTE_EXEC_CE_TYPE (If x_12_x6_1_ x_11_x6_2_ x_10_x6_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «If_1» 49 5)) [v2_1; v2_2; v2_3] ∧ COMPUTE_EXEC_CE_TYPE x_12_x6_1_ v2_1 ∧
       COMPUTE_EXEC_CE_TYPE x_11_x6_2_ v2_2 ∧ COMPUTE_EXEC_CE_TYPE x_10_x6_3_ v2_3) ∧
  ∀x_14_x7_1_ x_13_x7_2_ v.
    COMPUTE_EXEC_CE_TYPE (Let x_14_x7_1_ x_13_x7_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Let_1» 49 6)) [v1_1; v1_2] ∧ COMPUTE_EXEC_CE_TYPE x_14_x7_1_ v1_1 ∧
      COMPUTE_EXEC_CE_TYPE x_13_x7_2_ v1_2 -/
def COMPUTE_EXEC_CE_TYPE : ce → semanticPrimitives.v → Prop
  | Const x_1_x1_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Const_1")) 49 0)) [v7_1] ∧ NUM x_1_x1_1_ v7_1
  | compute_exec.Var x_2_x2_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Var_2")) 49 1)) [v6_1] ∧ NUM x_2_x2_1_ v6_1
  | Monop x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Monop")) 49 2)) [v5_1, v5_2] ∧
        Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE x_4_x3_1_ v5_1 ∧ COMPUTE_EXEC_CE_TYPE x_3_x3_2_ v5_2
  | compute_exec.Binop x_7_x4_1_ x_6_x4_2_ x_5_x4_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "Binop_1")) 49 3)) [v4_1, v4_2, v4_3] ∧
        Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) x_7_x4_1_ v4_1 ∧
          COMPUTE_EXEC_CE_TYPE x_6_x4_2_ v4_2 ∧ COMPUTE_EXEC_CE_TYPE x_5_x4_3_ v4_3
  | compute_exec.App x_9_x5_1_ x_8_x5_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "App_1")) 49 4)) [v3_1, v3_2] ∧
        NUM x_9_x5_1_ v3_1 ∧ LIST_TYPE COMPUTE_EXEC_CE_TYPE x_8_x5_2_ v3_2
  | compute_exec.If x_12_x6_1_ x_11_x6_2_ x_10_x6_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "If_1")) 49 5)) [v2_1, v2_2, v2_3] ∧
        COMPUTE_EXEC_CE_TYPE x_12_x6_1_ v2_1 ∧ COMPUTE_EXEC_CE_TYPE x_11_x6_2_ v2_2 ∧ COMPUTE_EXEC_CE_TYPE x_10_x6_3_ v2_3
  | compute_exec.Let x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Let_1")) 49 6)) [v1_1, v1_2] ∧
        COMPUTE_EXEC_CE_TYPE x_14_x7_1_ v1_1 ∧ COMPUTE_EXEC_CE_TYPE x_13_x7_2_ v1_2

end candle_kernelProg
