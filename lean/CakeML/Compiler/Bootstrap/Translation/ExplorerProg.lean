import CakeML.Basis.AstProg
import CakeML.Compiler.Backend.PresLang
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace explorerProg
open HOL
open AstProg (OPB_TYPE OPB_v SHIFT_TYPE SHIFT_v TEST_TYPE TEST_v THUNK_OP_TYPE THUNK_OP_v WORD_SIZE_TYPE WORD_SIZE_v)
open ast (opb shift test thunk_op word_size)
open backend_common (Andw None Orw SmallAdd SmallDiv SmallEqual SmallGreater SmallGreaterEq SmallLess SmallLessEq SmallMod SmallMult SmallSub SourceLoc Xor opw smallnum_op tra)
open bvi (LetCall Return)
open closLang (AllocGlobal App BlockOp BoolNot BoolTest BoundsCheckArray BoundsCheckBit BoundsCheckBlock BoundsCheckByte Build Con ConcatByteVec ConfigGC ConsExtend Const ConstCons ConstInt ConstStr ConstWord64 Constant CopyByte CopyWord DerefBit DerefByte DerefByteVec El ElemAt EqualConst FFI FP_bop FP_cmp FP_top FP_uop FinaliseCons Fn FromList FromListByte GlobOp Global GlobalsPtr GreaterEq Install IntOp IsSmallnum Label LenEq Length LengthBlock LengthByte LengthByteVec LessEq Letrec ListAppend MemOp Mult MutCons PolyCompare PtrEqual Ref RefArray RefByte ScanByte SetGlobal SetGlobalsPtr Smallnum Str StringCmp TagEq TagLenEq ThunkOp ToListByte Update UpdateBit UpdateByte UpdateCons W64 WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt XorByte block_op const const_part glob_op int_op mem_op op word_op)
open fpSem (FP_Abs FP_Add FP_Div FP_Equal FP_Fma FP_Greater FP_GreaterEqual FP_Less FP_LessEqual FP_Mul FP_Neg FP_Sqrt FP_Sub fp_bop fp_cmp_t fp_top fp_uop)
open ml_translator (BOOL BOOL_v INT INT_v LIST_TYPE LIST_v NUM NUM_v PAIR_TYPE STRING_TYPE STRING_v WORD WORD_v)
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp stamp v)
open std_prelude (OPTION_TYPE OPTION_v)

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CLOSLANG_CONST_PART_TYPE (Con x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Con_1» 83 0)) [v4_1; v4_2] ∧ NUM x_2_x1_1_ v4_1 ∧ LIST_TYPE NUM x_1_x1_2_ v4_2) ∧
  (∀x_3_x2_1_ v.
     CLOSLANG_CONST_PART_TYPE (Int x_3_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Int_1» 83 1)) [v3_1] ∧ INT x_3_x2_1_ v3_1) ∧
  (∀x_4_x3_1_ v.
     CLOSLANG_CONST_PART_TYPE (Str x_4_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Str» 83 2)) [v2_1] ∧ STRING_TYPE x_4_x3_1_ v2_1) ∧
  ∀x_5_x4_1_ v.
    CLOSLANG_CONST_PART_TYPE (W64 x_5_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «W64» 83 3)) [v1_1] ∧ WORD x_5_x4_1_ v1_1 -/
def CLOSLANG_CONST_PART_TYPE : const_part → semanticPrimitives.v → Prop
  | Con x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Con_1")) 83 0)) [v4_1, v4_2] ∧
        NUM x_2_x1_1_ v4_1 ∧ LIST_TYPE NUM x_1_x1_2_ v4_2
  | const_part.Int x_3_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Int_1")) 83 1)) [v3_1] ∧ INT x_3_x2_1_ v3_1
  | Str x_4_x3_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Str")) 83 2)) [v2_1] ∧ STRING_TYPE x_4_x3_1_ v2_1
  | W64 x_5_x4_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "W64")) 83 3)) [v1_1] ∧ WORD x_5_x4_1_ v1_1

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CLOSLANG_CONST_TYPE (ConstCons x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Constcons» 84 0)) [v4_1; v4_2] ∧ NUM x_2_x1_1_ v4_1 ∧
       LIST_TYPE CLOSLANG_CONST_TYPE x_1_x1_2_ v4_2) ∧
  (∀x_3_x2_1_ v.
     CLOSLANG_CONST_TYPE (ConstInt x_3_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Constint» 84 1)) [v3_1] ∧ INT x_3_x2_1_ v3_1) ∧
  (∀x_4_x3_1_ v.
     CLOSLANG_CONST_TYPE (ConstStr x_4_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Conststr» 84 2)) [v2_1] ∧ STRING_TYPE x_4_x3_1_ v2_1) ∧
  ∀x_5_x4_1_ v.
    CLOSLANG_CONST_TYPE (ConstWord64 x_5_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Constword64» 84 3)) [v1_1] ∧ WORD x_5_x4_1_ v1_1 -/
def CLOSLANG_CONST_TYPE : const → semanticPrimitives.v → Prop
  | ConstCons x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Constcons")) 84 0)) [v4_1, v4_2] ∧
        NUM x_2_x1_1_ v4_1 ∧ LIST_TYPE CLOSLANG_CONST_TYPE x_1_x1_2_ v4_2
  | ConstInt x_3_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Constint")) 84 1)) [v3_1] ∧ INT x_3_x2_1_ v3_1
  | ConstStr x_4_x3_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Conststr")) 84 2)) [v2_1] ∧ STRING_TYPE x_4_x3_1_ v2_1
  | ConstWord64 x_5_x4_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Constword64")) 84 3)) [v1_1] ∧ WORD x_5_x4_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (Cons x_1_x1_1_) v ⇔
     ∃v18_1. v = Conv (SOME (TypeStamp «Cons_1» 85 0)) [v18_1] ∧ NUM x_1_x1_1_ v18_1) ∧
  (∀x_2_x2_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (ElemAt x_2_x2_1_) v ⇔
     ∃v17_1. v = Conv (SOME (TypeStamp «Elemat» 85 1)) [v17_1] ∧ NUM x_2_x2_1_ v17_1) ∧
  (∀x_4_x3_1_ x_3_x3_2_ v.
     CLOSLANG_BLOCK_OP_TYPE (TagLenEq x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v16_1 v16_2.
       v = Conv (SOME (TypeStamp «Tagleneq_1» 85 2)) [v16_1; v16_2] ∧ NUM x_4_x3_1_ v16_1 ∧ NUM x_3_x3_2_ v16_2) ∧
  (∀x_5_x4_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (LenEq x_5_x4_1_) v ⇔
     ∃v15_1. v = Conv (SOME (TypeStamp «Leneq_1» 85 3)) [v15_1] ∧ NUM x_5_x4_1_ v15_1) ∧
  (∀x_6_x5_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (TagEq x_6_x5_1_) v ⇔
     ∃v14_1. v = Conv (SOME (TypeStamp «Tageq» 85 4)) [v14_1] ∧ NUM x_6_x5_1_ v14_1) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE LengthBlock v ⇔ v = Conv (SOME (TypeStamp «Lengthblock» 85 5)) []) ∧
  (∀x_7_x7_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (BoolTest x_7_x7_1_) v ⇔
     ∃v12_1. v = Conv (SOME (TypeStamp «Booltest» 85 6)) [v12_1] ∧ TEST_TYPE x_7_x7_1_ v12_1) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE BoolNot v ⇔ v = Conv (SOME (TypeStamp «Boolnot» 85 7)) []) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE BoundsCheckBlock v ⇔ v = Conv (SOME (TypeStamp «Boundscheckblock» 85 8)) []) ∧
  (∀x_8_x10_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (ConsExtend x_8_x10_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Consextend» 85 9)) [v9_1] ∧ NUM x_8_x10_1_ v9_1) ∧
  (∀x_9_x11_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (FromList x_9_x11_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Fromlist» 85 10)) [v8_1] ∧ NUM x_9_x11_1_ v8_1) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE ListAppend v ⇔ v = Conv (SOME (TypeStamp «Listappend» 85 11)) []) ∧
  (∀x_10_x13_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (Constant x_10_x13_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Constant» 85 12)) [v6_1] ∧ CLOSLANG_CONST_TYPE x_10_x13_1_ v6_1) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE Equal v ⇔ v = Conv (SOME (TypeStamp «Equal_2» 85 13)) []) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE PolyCompare v ⇔ v = Conv (SOME (TypeStamp «Polycompare» 85 14)) []) ∧
  (∀v. CLOSLANG_BLOCK_OP_TYPE PtrEqual v ⇔ v = Conv (SOME (TypeStamp «Ptrequal» 85 15)) []) ∧
  (∀x_11_x17_1_ v.
     CLOSLANG_BLOCK_OP_TYPE (EqualConst x_11_x17_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Equalconst» 85 16)) [v2_1] ∧ CLOSLANG_CONST_PART_TYPE x_11_x17_1_ v2_1) ∧
  ∀x_12_x18_1_ v.
    CLOSLANG_BLOCK_OP_TYPE (Build x_12_x18_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Build» 85 17)) [v1_1] ∧ LIST_TYPE CLOSLANG_CONST_PART_TYPE x_12_x18_1_ v1_1 -/
def CLOSLANG_BLOCK_OP_TYPE : block_op → semanticPrimitives.v → Prop
  | closLang.Cons x_1_x1_1_, v =>
    ∃ v18_1, v = Conv (some (TypeStamp (implode (lit "Cons_1")) 85 0)) [v18_1] ∧ NUM x_1_x1_1_ v18_1
  | ElemAt x_2_x2_1_, v =>
    ∃ v17_1, v = Conv (some (TypeStamp (implode (lit "Elemat")) 85 1)) [v17_1] ∧ NUM x_2_x2_1_ v17_1
  | TagLenEq x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v16_1 v16_2,
      v = Conv (some (TypeStamp (implode (lit "Tagleneq_1")) 85 2)) [v16_1, v16_2] ∧
        NUM x_4_x3_1_ v16_1 ∧ NUM x_3_x3_2_ v16_2
  | LenEq x_5_x4_1_, v =>
    ∃ v15_1, v = Conv (some (TypeStamp (implode (lit "Leneq_1")) 85 3)) [v15_1] ∧ NUM x_5_x4_1_ v15_1
  | TagEq x_6_x5_1_, v =>
    ∃ v14_1, v = Conv (some (TypeStamp (implode (lit "Tageq")) 85 4)) [v14_1] ∧ NUM x_6_x5_1_ v14_1
  | LengthBlock, v => v = Conv (some (TypeStamp (implode (lit "Lengthblock")) 85 5)) []
  | BoolTest x_7_x7_1_, v =>
    ∃ v12_1, v = Conv (some (TypeStamp (implode (lit "Booltest")) 85 6)) [v12_1] ∧ TEST_TYPE x_7_x7_1_ v12_1
  | BoolNot, v => v = Conv (some (TypeStamp (implode (lit "Boolnot")) 85 7)) []
  | BoundsCheckBlock, v => v = Conv (some (TypeStamp (implode (lit "Boundscheckblock")) 85 8)) []
  | ConsExtend x_8_x10_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Consextend")) 85 9)) [v9_1] ∧ NUM x_8_x10_1_ v9_1
  | FromList x_9_x11_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Fromlist")) 85 10)) [v8_1] ∧ NUM x_9_x11_1_ v8_1
  | ListAppend, v => v = Conv (some (TypeStamp (implode (lit "Listappend")) 85 11)) []
  | Constant x_10_x13_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Constant")) 85 12)) [v6_1] ∧ CLOSLANG_CONST_TYPE x_10_x13_1_ v6_1
  | closLang.Equal, v => v = Conv (some (TypeStamp (implode (lit "Equal_2")) 85 13)) []
  | PolyCompare, v => v = Conv (some (TypeStamp (implode (lit "Polycompare")) 85 14)) []
  | PtrEqual, v => v = Conv (some (TypeStamp (implode (lit "Ptrequal")) 85 15)) []
  | EqualConst x_11_x17_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Equalconst")) 85 16)) [v2_1] ∧ CLOSLANG_CONST_PART_TYPE x_11_x17_1_ v2_1
  | Build x_12_x18_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Build")) 85 17)) [v1_1] ∧
        LIST_TYPE CLOSLANG_CONST_PART_TYPE x_12_x18_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     CLOSLANG_GLOB_OP_TYPE (Global x_1_x1_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Global» 82 0)) [v5_1] ∧ NUM x_1_x1_1_ v5_1) ∧
  (∀x_2_x2_1_ v.
     CLOSLANG_GLOB_OP_TYPE (SetGlobal x_2_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Setglobal» 82 1)) [v4_1] ∧ NUM x_2_x2_1_ v4_1) ∧
  (∀v. CLOSLANG_GLOB_OP_TYPE AllocGlobal v ⇔ v = Conv (SOME (TypeStamp «Allocglobal» 82 2)) []) ∧
  (∀v. CLOSLANG_GLOB_OP_TYPE GlobalsPtr v ⇔ v = Conv (SOME (TypeStamp «Globalsptr» 82 3)) []) ∧
  ∀v. CLOSLANG_GLOB_OP_TYPE SetGlobalsPtr v ⇔ v = Conv (SOME (TypeStamp «Setglobalsptr» 82 4)) [] -/
def CLOSLANG_GLOB_OP_TYPE : glob_op → semanticPrimitives.v → Prop
  | Global x_1_x1_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Global")) 82 0)) [v5_1] ∧ NUM x_1_x1_1_ v5_1
  | SetGlobal x_2_x2_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Setglobal")) 82 1)) [v4_1] ∧ NUM x_2_x2_1_ v4_1
  | AllocGlobal, v => v = Conv (some (TypeStamp (implode (lit "Allocglobal")) 82 2)) []
  | GlobalsPtr, v => v = Conv (some (TypeStamp (implode (lit "Globalsptr")) 82 3)) []
  | SetGlobalsPtr, v => v = Conv (some (TypeStamp (implode (lit "Setglobalsptr")) 82 4)) []

/- HOL4: (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallAdd v ⇔ v = Conv (SOME (TypeStamp «Smalladd» 92 0)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallSub v ⇔ v = Conv (SOME (TypeStamp «Smallsub» 92 1)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallMult v ⇔ v = Conv (SOME (TypeStamp «Smallmult» 92 2)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallDiv v ⇔ v = Conv (SOME (TypeStamp «Smalldiv» 92 3)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallMod v ⇔ v = Conv (SOME (TypeStamp «Smallmod» 92 4)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallLess v ⇔ v = Conv (SOME (TypeStamp «Smallless» 92 5)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallLessEq v ⇔ v = Conv (SOME (TypeStamp «Smalllesseq» 92 6)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallGreater v ⇔ v = Conv (SOME (TypeStamp «Smallgreater» 92 7)) []) ∧
  (∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallGreaterEq v ⇔ v = Conv (SOME (TypeStamp «Smallgreatereq» 92 8)) []) ∧
  ∀v. BACKEND_COMMON_SMALLNUM_OP_TYPE SmallEqual v ⇔ v = Conv (SOME (TypeStamp «Smallequal» 92 9)) [] -/
def BACKEND_COMMON_SMALLNUM_OP_TYPE : smallnum_op → semanticPrimitives.v → Prop
  | SmallAdd, v => v = Conv (some (TypeStamp (implode (lit "Smalladd")) 92 0)) []
  | SmallSub, v => v = Conv (some (TypeStamp (implode (lit "Smallsub")) 92 1)) []
  | SmallMult, v => v = Conv (some (TypeStamp (implode (lit "Smallmult")) 92 2)) []
  | SmallDiv, v => v = Conv (some (TypeStamp (implode (lit "Smalldiv")) 92 3)) []
  | SmallMod, v => v = Conv (some (TypeStamp (implode (lit "Smallmod")) 92 4)) []
  | SmallLess, v => v = Conv (some (TypeStamp (implode (lit "Smallless")) 92 5)) []
  | SmallLessEq, v => v = Conv (some (TypeStamp (implode (lit "Smalllesseq")) 92 6)) []
  | SmallGreater, v => v = Conv (some (TypeStamp (implode (lit "Smallgreater")) 92 7)) []
  | SmallGreaterEq, v => v = Conv (some (TypeStamp (implode (lit "Smallgreatereq")) 92 8)) []
  | SmallEqual, v => v = Conv (some (TypeStamp (implode (lit "Smallequal")) 92 9)) []

/- HOL4: (∀x_1_x1_1_ v.
     CLOSLANG_INT_OP_TYPE (Const x_1_x1_1_) v ⇔
     ∃v12_1. v = Conv (SOME (TypeStamp «Const_2» 93 0)) [v12_1] ∧ INT x_1_x1_1_ v12_1) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add_2» 93 1)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub_2» 93 2)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Mult v ⇔ v = Conv (SOME (TypeStamp «Mult» 93 3)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Div v ⇔ v = Conv (SOME (TypeStamp «Div_2» 93 4)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Mod v ⇔ v = Conv (SOME (TypeStamp «Mod» 93 5)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Less v ⇔ v = Conv (SOME (TypeStamp «Less_2» 93 6)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE LessEq v ⇔ v = Conv (SOME (TypeStamp «Lesseq» 93 7)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE Greater v ⇔ v = Conv (SOME (TypeStamp «Greater_1» 93 8)) []) ∧
  (∀v. CLOSLANG_INT_OP_TYPE GreaterEq v ⇔ v = Conv (SOME (TypeStamp «Greatereq» 93 9)) []) ∧
  (∀x_2_x11_1_ v.
     CLOSLANG_INT_OP_TYPE (IsSmallnum x_2_x11_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Issmallnum» 93 10)) [v2_1] ∧ BOOL x_2_x11_1_ v2_1) ∧
  ∀x_3_x12_1_ v.
    CLOSLANG_INT_OP_TYPE (Smallnum x_3_x12_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Smallnum» 93 11)) [v1_1] ∧ BACKEND_COMMON_SMALLNUM_OP_TYPE x_3_x12_1_ v1_1 -/
def CLOSLANG_INT_OP_TYPE : int_op → semanticPrimitives.v → Prop
  | Const x_1_x1_1_, v =>
    ∃ v12_1, v = Conv (some (TypeStamp (implode (lit "Const_2")) 93 0)) [v12_1] ∧ INT x_1_x1_1_ v12_1
  | int_op.Add, v => v = Conv (some (TypeStamp (implode (lit "Add_2")) 93 1)) []
  | int_op.Sub, v => v = Conv (some (TypeStamp (implode (lit "Sub_2")) 93 2)) []
  | Mult, v => v = Conv (some (TypeStamp (implode (lit "Mult")) 93 3)) []
  | int_op.Div, v => v = Conv (some (TypeStamp (implode (lit "Div_2")) 93 4)) []
  | int_op.Mod, v => v = Conv (some (TypeStamp (implode (lit "Mod")) 93 5)) []
  | closLang.Less, v => v = Conv (some (TypeStamp (implode (lit "Less_2")) 93 6)) []
  | LessEq, v => v = Conv (some (TypeStamp (implode (lit "Lesseq")) 93 7)) []
  | closLang.Greater, v => v = Conv (some (TypeStamp (implode (lit "Greater_1")) 93 8)) []
  | GreaterEq, v => v = Conv (some (TypeStamp (implode (lit "Greatereq")) 93 9)) []
  | IsSmallnum x_2_x11_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Issmallnum")) 93 10)) [v2_1] ∧ BOOL x_2_x11_1_ v2_1
  | Smallnum x_3_x12_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Smallnum")) 93 11)) [v1_1] ∧
        BACKEND_COMMON_SMALLNUM_OP_TYPE x_3_x12_1_ v1_1

/- HOL4: (∀v. CLOSLANG_MEM_OP_TYPE Ref v ⇔ v = Conv (SOME (TypeStamp «Ref» 81 0)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE Update v ⇔ v = Conv (SOME (TypeStamp «Update» 81 1)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE El v ⇔ v = Conv (SOME (TypeStamp «El_1» 81 2)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE Length v ⇔ v = Conv (SOME (TypeStamp «Length» 81 3)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE LengthByte v ⇔ v = Conv (SOME (TypeStamp «Lengthbyte» 81 4)) []) ∧
  (∀x_1_x6_1_ v.
     CLOSLANG_MEM_OP_TYPE (RefByte x_1_x6_1_) v ⇔
     ∃v23_1. v = Conv (SOME (TypeStamp «Refbyte» 81 5)) [v23_1] ∧ BOOL x_1_x6_1_ v23_1) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE RefArray v ⇔ v = Conv (SOME (TypeStamp «Refarray» 81 6)) []) ∧
  (∀x_2_x8_1_ v.
     CLOSLANG_MEM_OP_TYPE (ScanByte x_2_x8_1_) v ⇔
     ∃v21_1. v = Conv (SOME (TypeStamp «Scanbyte» 81 7)) [v21_1] ∧ BOOL x_2_x8_1_ v21_1) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE DerefByte v ⇔ v = Conv (SOME (TypeStamp «Derefbyte» 81 8)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE UpdateByte v ⇔ v = Conv (SOME (TypeStamp «Updatebyte» 81 9)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE DerefBit v ⇔ v = Conv (SOME (TypeStamp «Derefbit» 81 10)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE UpdateBit v ⇔ v = Conv (SOME (TypeStamp «Updatebit» 81 11)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE ConcatByteVec v ⇔ v = Conv (SOME (TypeStamp «Concatbytevec» 81 12)) []) ∧
  (∀x_3_x14_1_ v.
     CLOSLANG_MEM_OP_TYPE (CopyWord x_3_x14_1_) v ⇔
     ∃v15_1. v = Conv (SOME (TypeStamp «Copyword» 81 13)) [v15_1] ∧ BOOL x_3_x14_1_ v15_1) ∧
  (∀x_4_x15_1_ v.
     CLOSLANG_MEM_OP_TYPE (CopyByte x_4_x15_1_) v ⇔
     ∃v14_1. v = Conv (SOME (TypeStamp «Copybyte» 81 14)) [v14_1] ∧ BOOL x_4_x15_1_ v14_1) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE FromListByte v ⇔ v = Conv (SOME (TypeStamp «Fromlistbyte» 81 15)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE ToListByte v ⇔ v = Conv (SOME (TypeStamp «Tolistbyte» 81 16)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE LengthByteVec v ⇔ v = Conv (SOME (TypeStamp «Lengthbytevec» 81 17)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE DerefByteVec v ⇔ v = Conv (SOME (TypeStamp «Derefbytevec» 81 18)) []) ∧
  (∀x_6_x20_1_ x_5_x20_2_ v.
     CLOSLANG_MEM_OP_TYPE (StringCmp x_6_x20_1_ x_5_x20_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Stringcmp» 81 19)) [v9_1; v9_2] ∧ BOOL x_6_x20_1_ v9_1 ∧ OPB_TYPE x_5_x20_2_ v9_2) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE XorByte v ⇔ v = Conv (SOME (TypeStamp «Xorbyte» 81 20)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE BoundsCheckArray v ⇔ v = Conv (SOME (TypeStamp «Boundscheckarray» 81 21)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE BoundsCheckBit v ⇔ v = Conv (SOME (TypeStamp «Boundscheckbit» 81 22)) []) ∧
  (∀x_7_x24_1_ v.
     CLOSLANG_MEM_OP_TYPE (BoundsCheckByte x_7_x24_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Boundscheckbyte» 81 23)) [v5_1] ∧ BOOL x_7_x24_1_ v5_1) ∧
  (∀x_9_x25_1_ x_8_x25_2_ v.
     CLOSLANG_MEM_OP_TYPE (MutCons x_9_x25_1_ x_8_x25_2_) v ⇔
     ∃v4_1 v4_2. v = Conv (SOME (TypeStamp «Mutcons» 81 24)) [v4_1; v4_2] ∧ NUM x_9_x25_1_ v4_1 ∧ NUM x_8_x25_2_ v4_2) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE UpdateCons v ⇔ v = Conv (SOME (TypeStamp «Updatecons» 81 25)) []) ∧
  (∀v. CLOSLANG_MEM_OP_TYPE FinaliseCons v ⇔ v = Conv (SOME (TypeStamp «Finalisecons» 81 26)) []) ∧
  ∀v. CLOSLANG_MEM_OP_TYPE ConfigGC v ⇔ v = Conv (SOME (TypeStamp «Configgc» 81 27)) [] -/
def CLOSLANG_MEM_OP_TYPE : mem_op → semanticPrimitives.v → Prop
  | Ref, v => v = Conv (some (TypeStamp (implode (lit "Ref")) 81 0)) []
  | Update, v => v = Conv (some (TypeStamp (implode (lit "Update")) 81 1)) []
  | El, v => v = Conv (some (TypeStamp (implode (lit "El_1")) 81 2)) []
  | Length, v => v = Conv (some (TypeStamp (implode (lit "Length")) 81 3)) []
  | LengthByte, v => v = Conv (some (TypeStamp (implode (lit "Lengthbyte")) 81 4)) []
  | RefByte x_1_x6_1_, v =>
    ∃ v23_1, v = Conv (some (TypeStamp (implode (lit "Refbyte")) 81 5)) [v23_1] ∧ BOOL x_1_x6_1_ v23_1
  | RefArray, v => v = Conv (some (TypeStamp (implode (lit "Refarray")) 81 6)) []
  | ScanByte x_2_x8_1_, v =>
    ∃ v21_1, v = Conv (some (TypeStamp (implode (lit "Scanbyte")) 81 7)) [v21_1] ∧ BOOL x_2_x8_1_ v21_1
  | DerefByte, v => v = Conv (some (TypeStamp (implode (lit "Derefbyte")) 81 8)) []
  | UpdateByte, v => v = Conv (some (TypeStamp (implode (lit "Updatebyte")) 81 9)) []
  | DerefBit, v => v = Conv (some (TypeStamp (implode (lit "Derefbit")) 81 10)) []
  | UpdateBit, v => v = Conv (some (TypeStamp (implode (lit "Updatebit")) 81 11)) []
  | ConcatByteVec, v => v = Conv (some (TypeStamp (implode (lit "Concatbytevec")) 81 12)) []
  | CopyWord x_3_x14_1_, v =>
    ∃ v15_1, v = Conv (some (TypeStamp (implode (lit "Copyword")) 81 13)) [v15_1] ∧ BOOL x_3_x14_1_ v15_1
  | CopyByte x_4_x15_1_, v =>
    ∃ v14_1, v = Conv (some (TypeStamp (implode (lit "Copybyte")) 81 14)) [v14_1] ∧ BOOL x_4_x15_1_ v14_1
  | FromListByte, v => v = Conv (some (TypeStamp (implode (lit "Fromlistbyte")) 81 15)) []
  | ToListByte, v => v = Conv (some (TypeStamp (implode (lit "Tolistbyte")) 81 16)) []
  | LengthByteVec, v => v = Conv (some (TypeStamp (implode (lit "Lengthbytevec")) 81 17)) []
  | DerefByteVec, v => v = Conv (some (TypeStamp (implode (lit "Derefbytevec")) 81 18)) []
  | StringCmp x_6_x20_1_ x_5_x20_2_, v =>
    ∃ v9_1 v9_2,
      v = Conv (some (TypeStamp (implode (lit "Stringcmp")) 81 19)) [v9_1, v9_2] ∧
        BOOL x_6_x20_1_ v9_1 ∧ OPB_TYPE x_5_x20_2_ v9_2
  | XorByte, v => v = Conv (some (TypeStamp (implode (lit "Xorbyte")) 81 20)) []
  | BoundsCheckArray, v => v = Conv (some (TypeStamp (implode (lit "Boundscheckarray")) 81 21)) []
  | BoundsCheckBit, v => v = Conv (some (TypeStamp (implode (lit "Boundscheckbit")) 81 22)) []
  | BoundsCheckByte x_7_x24_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Boundscheckbyte")) 81 23)) [v5_1] ∧ BOOL x_7_x24_1_ v5_1
  | MutCons x_9_x25_1_ x_8_x25_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Mutcons")) 81 24)) [v4_1, v4_2] ∧ NUM x_9_x25_1_ v4_1 ∧ NUM x_8_x25_2_ v4_2
  | UpdateCons, v => v = Conv (some (TypeStamp (implode (lit "Updatecons")) 81 25)) []
  | FinaliseCons, v => v = Conv (some (TypeStamp (implode (lit "Finalisecons")) 81 26)) []
  | ConfigGC, v => v = Conv (some (TypeStamp (implode (lit "Configgc")) 81 27)) []

/- HOL4: (∀v. BACKEND_COMMON_OPW_TYPE Andw v ⇔ v = Conv (SOME (TypeStamp «Andw» 90 0)) []) ∧
  (∀v. BACKEND_COMMON_OPW_TYPE Orw v ⇔ v = Conv (SOME (TypeStamp «Orw» 90 1)) []) ∧
  (∀v. BACKEND_COMMON_OPW_TYPE Xor v ⇔ v = Conv (SOME (TypeStamp «Xor_1» 90 2)) []) ∧
  (∀v. BACKEND_COMMON_OPW_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add_1» 90 3)) []) ∧
  ∀v. BACKEND_COMMON_OPW_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub_1» 90 4)) [] -/
def BACKEND_COMMON_OPW_TYPE : opw → semanticPrimitives.v → Prop
  | Andw, v => v = Conv (some (TypeStamp (implode (lit "Andw")) 90 0)) []
  | Orw, v => v = Conv (some (TypeStamp (implode (lit "Orw")) 90 1)) []
  | Xor, v => v = Conv (some (TypeStamp (implode (lit "Xor_1")) 90 2)) []
  | backend_common.Add, v => v = Conv (some (TypeStamp (implode (lit "Add_1")) 90 3)) []
  | backend_common.Sub, v => v = Conv (some (TypeStamp (implode (lit "Sub_1")) 90 4)) []

/- HOL4: (∀v. FPSEM_FP_BOP_TYPE FP_Add v ⇔ v = Conv (SOME (TypeStamp «Fp_add» 87 0)) []) ∧
  (∀v. FPSEM_FP_BOP_TYPE FP_Sub v ⇔ v = Conv (SOME (TypeStamp «Fp_sub» 87 1)) []) ∧
  (∀v. FPSEM_FP_BOP_TYPE FP_Mul v ⇔ v = Conv (SOME (TypeStamp «Fp_mul» 87 2)) []) ∧
  ∀v. FPSEM_FP_BOP_TYPE FP_Div v ⇔ v = Conv (SOME (TypeStamp «Fp_div» 87 3)) [] -/
def FPSEM_FP_BOP_TYPE : fp_bop → semanticPrimitives.v → Prop
  | FP_Add, v => v = Conv (some (TypeStamp (implode (lit "Fp_add")) 87 0)) []
  | FP_Sub, v => v = Conv (some (TypeStamp (implode (lit "Fp_sub")) 87 1)) []
  | FP_Mul, v => v = Conv (some (TypeStamp (implode (lit "Fp_mul")) 87 2)) []
  | FP_Div, v => v = Conv (some (TypeStamp (implode (lit "Fp_div")) 87 3)) []

/- HOL4: (∀v. FPSEM_FP_CMP_TYPE FP_Less v ⇔ v = Conv (SOME (TypeStamp «Fp_less» 89 0)) []) ∧
  (∀v. FPSEM_FP_CMP_TYPE FP_LessEqual v ⇔ v = Conv (SOME (TypeStamp «Fp_lessequal» 89 1)) []) ∧
  (∀v. FPSEM_FP_CMP_TYPE FP_Greater v ⇔ v = Conv (SOME (TypeStamp «Fp_greater» 89 2)) []) ∧
  (∀v. FPSEM_FP_CMP_TYPE FP_GreaterEqual v ⇔ v = Conv (SOME (TypeStamp «Fp_greaterequal» 89 3)) []) ∧
  ∀v. FPSEM_FP_CMP_TYPE FP_Equal v ⇔ v = Conv (SOME (TypeStamp «Fp_equal» 89 4)) [] -/
def FPSEM_FP_CMP_TYPE : fp_cmp_t → semanticPrimitives.v → Prop
  | FP_Less, v => v = Conv (some (TypeStamp (implode (lit "Fp_less")) 89 0)) []
  | FP_LessEqual, v => v = Conv (some (TypeStamp (implode (lit "Fp_lessequal")) 89 1)) []
  | FP_Greater, v => v = Conv (some (TypeStamp (implode (lit "Fp_greater")) 89 2)) []
  | FP_GreaterEqual, v => v = Conv (some (TypeStamp (implode (lit "Fp_greaterequal")) 89 3)) []
  | FP_Equal, v => v = Conv (some (TypeStamp (implode (lit "Fp_equal")) 89 4)) []

/- HOL4: ∀v. FPSEM_FP_TOP_TYPE FP_Fma v ⇔ v = Conv (SOME (TypeStamp «Fp_fma» 86 0)) [] -/
def FPSEM_FP_TOP_TYPE : fp_top → semanticPrimitives.v → Prop
  | FP_Fma, v => v = Conv (some (TypeStamp (implode (lit "Fp_fma")) 86 0)) []

/- HOL4: (∀v. FPSEM_FP_UOP_TYPE FP_Abs v ⇔ v = Conv (SOME (TypeStamp «Fp_abs» 88 0)) []) ∧
  (∀v. FPSEM_FP_UOP_TYPE FP_Neg v ⇔ v = Conv (SOME (TypeStamp «Fp_neg» 88 1)) []) ∧
  ∀v. FPSEM_FP_UOP_TYPE FP_Sqrt v ⇔ v = Conv (SOME (TypeStamp «Fp_sqrt» 88 2)) [] -/
def FPSEM_FP_UOP_TYPE : fp_uop → semanticPrimitives.v → Prop
  | FP_Abs, v => v = Conv (some (TypeStamp (implode (lit "Fp_abs")) 88 0)) []
  | FP_Neg, v => v = Conv (some (TypeStamp (implode (lit "Fp_neg")) 88 1)) []
  | FP_Sqrt, v => v = Conv (some (TypeStamp (implode (lit "Fp_sqrt")) 88 2)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CLOSLANG_WORD_OP_TYPE (WordOpw x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Wordopw» 91 0)) [v11_1; v11_2] ∧ WORD_SIZE_TYPE x_2_x1_1_ v11_1 ∧
       BACKEND_COMMON_OPW_TYPE x_1_x1_2_ v11_2) ∧
  (∀x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ v.
     CLOSLANG_WORD_OP_TYPE (WordShift x_5_x2_1_ x_4_x2_2_ x_3_x2_3_) v ⇔
     ∃v10_1 v10_2 v10_3.
       v = Conv (SOME (TypeStamp «Wordshift» 91 1)) [v10_1; v10_2; v10_3] ∧ WORD_SIZE_TYPE x_5_x2_1_ v10_1 ∧
       SHIFT_TYPE x_4_x2_2_ v10_2 ∧ NUM x_3_x2_3_ v10_3) ∧
  (∀x_7_x3_1_ x_6_x3_2_ v.
     CLOSLANG_WORD_OP_TYPE (WordShiftVar x_7_x3_1_ x_6_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Wordshiftvar» 91 2)) [v9_1; v9_2] ∧ WORD_SIZE_TYPE x_7_x3_1_ v9_1 ∧
       SHIFT_TYPE x_6_x3_2_ v9_2) ∧
  (∀x_9_x4_1_ x_8_x4_2_ v.
     CLOSLANG_WORD_OP_TYPE (WordTest x_9_x4_1_ x_8_x4_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Wordtest» 91 3)) [v8_1; v8_2] ∧ WORD_SIZE_TYPE x_9_x4_1_ v8_1 ∧
       TEST_TYPE x_8_x4_2_ v8_2) ∧
  (∀v. CLOSLANG_WORD_OP_TYPE WordFromInt v ⇔ v = Conv (SOME (TypeStamp «Wordfromint» 91 4)) []) ∧
  (∀v. CLOSLANG_WORD_OP_TYPE WordToInt v ⇔ v = Conv (SOME (TypeStamp «Wordtoint» 91 5)) []) ∧
  (∀x_10_x7_1_ v.
     CLOSLANG_WORD_OP_TYPE (WordFromWord x_10_x7_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Wordfromword» 91 6)) [v5_1] ∧ BOOL x_10_x7_1_ v5_1) ∧
  (∀x_11_x8_1_ v.
     CLOSLANG_WORD_OP_TYPE (FP_cmp x_11_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Fp_cmp» 91 7)) [v4_1] ∧ FPSEM_FP_CMP_TYPE x_11_x8_1_ v4_1) ∧
  (∀x_12_x9_1_ v.
     CLOSLANG_WORD_OP_TYPE (FP_uop x_12_x9_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Fp_uop» 91 8)) [v3_1] ∧ FPSEM_FP_UOP_TYPE x_12_x9_1_ v3_1) ∧
  (∀x_13_x10_1_ v.
     CLOSLANG_WORD_OP_TYPE (FP_bop x_13_x10_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Fp_bop» 91 9)) [v2_1] ∧ FPSEM_FP_BOP_TYPE x_13_x10_1_ v2_1) ∧
  ∀x_14_x11_1_ v.
    CLOSLANG_WORD_OP_TYPE (FP_top x_14_x11_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Fp_top» 91 10)) [v1_1] ∧ FPSEM_FP_TOP_TYPE x_14_x11_1_ v1_1 -/
def CLOSLANG_WORD_OP_TYPE : word_op → semanticPrimitives.v → Prop
  | WordOpw x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v11_1 v11_2,
      v = Conv (some (TypeStamp (implode (lit "Wordopw")) 91 0)) [v11_1, v11_2] ∧
        WORD_SIZE_TYPE x_2_x1_1_ v11_1 ∧ BACKEND_COMMON_OPW_TYPE x_1_x1_2_ v11_2
  | WordShift x_5_x2_1_ x_4_x2_2_ x_3_x2_3_, v =>
    ∃ v10_1 v10_2 v10_3,
      v = Conv (some (TypeStamp (implode (lit "Wordshift")) 91 1)) [v10_1, v10_2, v10_3] ∧
        WORD_SIZE_TYPE x_5_x2_1_ v10_1 ∧ SHIFT_TYPE x_4_x2_2_ v10_2 ∧ NUM x_3_x2_3_ v10_3
  | WordShiftVar x_7_x3_1_ x_6_x3_2_, v =>
    ∃ v9_1 v9_2,
      v = Conv (some (TypeStamp (implode (lit "Wordshiftvar")) 91 2)) [v9_1, v9_2] ∧
        WORD_SIZE_TYPE x_7_x3_1_ v9_1 ∧ SHIFT_TYPE x_6_x3_2_ v9_2
  | WordTest x_9_x4_1_ x_8_x4_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Wordtest")) 91 3)) [v8_1, v8_2] ∧
        WORD_SIZE_TYPE x_9_x4_1_ v8_1 ∧ TEST_TYPE x_8_x4_2_ v8_2
  | WordFromInt, v => v = Conv (some (TypeStamp (implode (lit "Wordfromint")) 91 4)) []
  | WordToInt, v => v = Conv (some (TypeStamp (implode (lit "Wordtoint")) 91 5)) []
  | WordFromWord x_10_x7_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Wordfromword")) 91 6)) [v5_1] ∧ BOOL x_10_x7_1_ v5_1
  | FP_cmp x_11_x8_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Fp_cmp")) 91 7)) [v4_1] ∧ FPSEM_FP_CMP_TYPE x_11_x8_1_ v4_1
  | FP_uop x_12_x9_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Fp_uop")) 91 8)) [v3_1] ∧ FPSEM_FP_UOP_TYPE x_12_x9_1_ v3_1
  | FP_bop x_13_x10_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Fp_bop")) 91 9)) [v2_1] ∧ FPSEM_FP_BOP_TYPE x_13_x10_1_ v2_1
  | FP_top x_14_x11_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Fp_top")) 91 10)) [v1_1] ∧ FPSEM_FP_TOP_TYPE x_14_x11_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     CLOSLANG_OP_TYPE (Label x_1_x1_1_) v ⇔ ∃v9_1. v = Conv (SOME (TypeStamp «Label» 94 0)) [v9_1] ∧ NUM x_1_x1_1_ v9_1) ∧
  (∀x_2_x2_1_ v.
     CLOSLANG_OP_TYPE (FFI x_2_x2_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Ffi» 94 1)) [v8_1] ∧ STRING_TYPE x_2_x2_1_ v8_1) ∧
  (∀x_3_x3_1_ v.
     CLOSLANG_OP_TYPE (IntOp x_3_x3_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Intop» 94 2)) [v7_1] ∧ CLOSLANG_INT_OP_TYPE x_3_x3_1_ v7_1) ∧
  (∀x_4_x4_1_ v.
     CLOSLANG_OP_TYPE (WordOp x_4_x4_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Wordop» 94 3)) [v6_1] ∧ CLOSLANG_WORD_OP_TYPE x_4_x4_1_ v6_1) ∧
  (∀x_5_x5_1_ v.
     CLOSLANG_OP_TYPE (BlockOp x_5_x5_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Blockop» 94 4)) [v5_1] ∧ CLOSLANG_BLOCK_OP_TYPE x_5_x5_1_ v5_1) ∧
  (∀x_6_x6_1_ v.
     CLOSLANG_OP_TYPE (GlobOp x_6_x6_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Globop» 94 5)) [v4_1] ∧ CLOSLANG_GLOB_OP_TYPE x_6_x6_1_ v4_1) ∧
  (∀x_7_x7_1_ v.
     CLOSLANG_OP_TYPE (MemOp x_7_x7_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Memop» 94 6)) [v3_1] ∧ CLOSLANG_MEM_OP_TYPE x_7_x7_1_ v3_1) ∧
  (∀v. CLOSLANG_OP_TYPE Install v ⇔ v = Conv (SOME (TypeStamp «Install» 94 7)) []) ∧
  ∀x_8_x9_1_ v.
    CLOSLANG_OP_TYPE (ThunkOp x_8_x9_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Thunkop» 94 8)) [v1_1] ∧ THUNK_OP_TYPE x_8_x9_1_ v1_1 -/
def CLOSLANG_OP_TYPE : op → semanticPrimitives.v → Prop
  | Label x_1_x1_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Label")) 94 0)) [v9_1] ∧ NUM x_1_x1_1_ v9_1
  | FFI x_2_x2_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Ffi")) 94 1)) [v8_1] ∧ STRING_TYPE x_2_x2_1_ v8_1
  | IntOp x_3_x3_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Intop")) 94 2)) [v7_1] ∧ CLOSLANG_INT_OP_TYPE x_3_x3_1_ v7_1
  | WordOp x_4_x4_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Wordop")) 94 3)) [v6_1] ∧ CLOSLANG_WORD_OP_TYPE x_4_x4_1_ v6_1
  | BlockOp x_5_x5_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Blockop")) 94 4)) [v5_1] ∧ CLOSLANG_BLOCK_OP_TYPE x_5_x5_1_ v5_1
  | GlobOp x_6_x6_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Globop")) 94 5)) [v4_1] ∧ CLOSLANG_GLOB_OP_TYPE x_6_x6_1_ v4_1
  | MemOp x_7_x7_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Memop")) 94 6)) [v3_1] ∧ CLOSLANG_MEM_OP_TYPE x_7_x7_1_ v3_1
  | Install, v => v = Conv (some (TypeStamp (implode (lit "Install")) 94 7)) []
  | ThunkOp x_8_x9_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Thunkop")) 94 8)) [v1_1] ∧ THUNK_OP_TYPE x_8_x9_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     BVI_EXP_TYPE (Var x_1_x1_1_) v ⇔ ∃v10_1. v = Conv (SOME (TypeStamp «Var_2» 99 0)) [v10_1] ∧ NUM x_1_x1_1_ v10_1) ∧
  (∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
     BVI_EXP_TYPE (If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «If_3» 99 1)) [v9_1; v9_2; v9_3] ∧ BVI_EXP_TYPE x_4_x2_1_ v9_1 ∧
       BVI_EXP_TYPE x_3_x2_2_ v9_2 ∧ BVI_EXP_TYPE x_2_x2_3_ v9_3) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     BVI_EXP_TYPE (Let x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Let_2» 99 2)) [v8_1; v8_2] ∧ LIST_TYPE BVI_EXP_TYPE x_6_x3_1_ v8_1 ∧
       BVI_EXP_TYPE x_5_x3_2_ v8_2) ∧
  (∀x_7_x4_1_ v.
     BVI_EXP_TYPE (Raise x_7_x4_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Raise_3» 99 3)) [v7_1] ∧ BVI_EXP_TYPE x_7_x4_1_ v7_1) ∧
  (∀x_8_x5_1_ v.
     BVI_EXP_TYPE (Tick x_8_x5_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Tick_3» 99 4)) [v6_1] ∧ BVI_EXP_TYPE x_8_x5_1_ v6_1) ∧
  (∀x_9_x6_4_ x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ v.
     BVI_EXP_TYPE (Call x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ x_9_x6_4_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4.
       v = Conv (SOME (TypeStamp «Call_3» 99 5)) [v5_1; v5_2; v5_3; v5_4] ∧ NUM x_12_x6_1_ v5_1 ∧
       OPTION_TYPE NUM x_11_x6_2_ v5_2 ∧ LIST_TYPE BVI_EXP_TYPE x_10_x6_3_ v5_3 ∧
       OPTION_TYPE BVI_EXP_TYPE x_9_x6_4_ v5_4) ∧
  (∀x_14_x7_1_ x_13_x7_2_ v.
     BVI_EXP_TYPE (Force x_14_x7_1_ x_13_x7_2_) v ⇔
     ∃v4_1 v4_2. v = Conv (SOME (TypeStamp «Force_2» 99 6)) [v4_1; v4_2] ∧ NUM x_14_x7_1_ v4_1 ∧ NUM x_13_x7_2_ v4_2) ∧
  (∀x_16_x8_1_ x_15_x8_2_ v.
     BVI_EXP_TYPE (Op x_16_x8_1_ x_15_x8_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Op_1» 99 7)) [v3_1; v3_2] ∧ CLOSLANG_OP_TYPE x_16_x8_1_ v3_1 ∧
       LIST_TYPE BVI_EXP_TYPE x_15_x8_2_ v3_2) ∧
  (∀x_21_x9_1_ x_20_x9_2_ x_19_x9_3_ x_18_x9_4_ x_17_x9_5_ v.
     BVI_EXP_TYPE (LetCall x_21_x9_1_ x_20_x9_2_ x_19_x9_3_ x_18_x9_4_ x_17_x9_5_) v ⇔
     ∃v2_1 v2_2 v2_3 v2_4 v2_5.
       v = Conv (SOME (TypeStamp «Letcall» 99 8)) [v2_1; v2_2; v2_3; v2_4; v2_5] ∧ NUM x_21_x9_1_ v2_1 ∧
       NUM x_20_x9_2_ v2_2 ∧ NUM x_19_x9_3_ v2_3 ∧ LIST_TYPE BVI_EXP_TYPE x_18_x9_4_ v2_4 ∧ BVI_EXP_TYPE x_17_x9_5_ v2_5) ∧
  ∀x_22_x10_1_ v.
    BVI_EXP_TYPE (Return x_22_x10_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Return_2» 99 9)) [v1_1] ∧ LIST_TYPE BVI_EXP_TYPE x_22_x10_1_ v1_1 -/
def BVI_EXP_TYPE : bvi.exp → semanticPrimitives.v → Prop
  | bvi.Var x_1_x1_1_, v =>
    ∃ v10_1, v = Conv (some (TypeStamp (implode (lit "Var_2")) 99 0)) [v10_1] ∧ NUM x_1_x1_1_ v10_1
  | bvi.If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v =>
    ∃ v9_1 v9_2 v9_3,
      v = Conv (some (TypeStamp (implode (lit "If_3")) 99 1)) [v9_1, v9_2, v9_3] ∧
        BVI_EXP_TYPE x_4_x2_1_ v9_1 ∧ BVI_EXP_TYPE x_3_x2_2_ v9_2 ∧ BVI_EXP_TYPE x_2_x2_3_ v9_3
  | bvi.Let x_6_x3_1_ x_5_x3_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Let_2")) 99 2)) [v8_1, v8_2] ∧
        LIST_TYPE BVI_EXP_TYPE x_6_x3_1_ v8_1 ∧ BVI_EXP_TYPE x_5_x3_2_ v8_2
  | bvi.Raise x_7_x4_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Raise_3")) 99 3)) [v7_1] ∧ BVI_EXP_TYPE x_7_x4_1_ v7_1
  | bvi.Tick x_8_x5_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Tick_3")) 99 4)) [v6_1] ∧ BVI_EXP_TYPE x_8_x5_1_ v6_1
  | bvi.Call x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ x_9_x6_4_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4,
      v = Conv (some (TypeStamp (implode (lit "Call_3")) 99 5)) [v5_1, v5_2, v5_3, v5_4] ∧
        NUM x_12_x6_1_ v5_1 ∧
          OPTION_TYPE NUM x_11_x6_2_ v5_2 ∧
            LIST_TYPE BVI_EXP_TYPE x_10_x6_3_ v5_3 ∧ OPTION_TYPE BVI_EXP_TYPE x_9_x6_4_ v5_4
  | bvi.Force x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Force_2")) 99 6)) [v4_1, v4_2] ∧ NUM x_14_x7_1_ v4_1 ∧ NUM x_13_x7_2_ v4_2
  | bvi.Op x_16_x8_1_ x_15_x8_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Op_1")) 99 7)) [v3_1, v3_2] ∧
        CLOSLANG_OP_TYPE x_16_x8_1_ v3_1 ∧ LIST_TYPE BVI_EXP_TYPE x_15_x8_2_ v3_2
  | LetCall x_21_x9_1_ x_20_x9_2_ x_19_x9_3_ x_18_x9_4_ x_17_x9_5_, v =>
    ∃ v2_1 v2_2 v2_3 v2_4 v2_5,
      v = Conv (some (TypeStamp (implode (lit "Letcall")) 99 8)) [v2_1, v2_2, v2_3, v2_4, v2_5] ∧
        NUM x_21_x9_1_ v2_1 ∧
          NUM x_20_x9_2_ v2_2 ∧
            NUM x_19_x9_3_ v2_3 ∧ LIST_TYPE BVI_EXP_TYPE x_18_x9_4_ v2_4 ∧ BVI_EXP_TYPE x_17_x9_5_ v2_5
  | Return x_22_x10_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Return_2")) 99 9)) [v1_1] ∧ LIST_TYPE BVI_EXP_TYPE x_22_x10_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     BVL_EXP_TYPE (Var x_1_x1_1_) v ⇔ ∃v9_1. v = Conv (SOME (TypeStamp «Var_1» 98 0)) [v9_1] ∧ NUM x_1_x1_1_ v9_1) ∧
  (∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
     BVL_EXP_TYPE (If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
     ∃v8_1 v8_2 v8_3.
       v = Conv (SOME (TypeStamp «If_2» 98 1)) [v8_1; v8_2; v8_3] ∧ BVL_EXP_TYPE x_4_x2_1_ v8_1 ∧
       BVL_EXP_TYPE x_3_x2_2_ v8_2 ∧ BVL_EXP_TYPE x_2_x2_3_ v8_3) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     BVL_EXP_TYPE (Let x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Let_1» 98 2)) [v7_1; v7_2] ∧ LIST_TYPE BVL_EXP_TYPE x_6_x3_1_ v7_1 ∧
       BVL_EXP_TYPE x_5_x3_2_ v7_2) ∧
  (∀x_7_x4_1_ v.
     BVL_EXP_TYPE (Raise x_7_x4_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Raise_2» 98 3)) [v6_1] ∧ BVL_EXP_TYPE x_7_x4_1_ v6_1) ∧
  (∀x_9_x5_1_ x_8_x5_2_ v.
     BVL_EXP_TYPE (Handle x_9_x5_1_ x_8_x5_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Handle_1» 98 4)) [v5_1; v5_2] ∧ BVL_EXP_TYPE x_9_x5_1_ v5_1 ∧
       BVL_EXP_TYPE x_8_x5_2_ v5_2) ∧
  (∀x_10_x6_1_ v.
     BVL_EXP_TYPE (Tick x_10_x6_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Tick_2» 98 5)) [v4_1] ∧ BVL_EXP_TYPE x_10_x6_1_ v4_1) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     BVL_EXP_TYPE (Call x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v3_1 v3_2 v3_3.
       v = Conv (SOME (TypeStamp «Call_2» 98 6)) [v3_1; v3_2; v3_3] ∧ NUM x_13_x7_1_ v3_1 ∧
       OPTION_TYPE NUM x_12_x7_2_ v3_2 ∧ LIST_TYPE BVL_EXP_TYPE x_11_x7_3_ v3_3) ∧
  (∀x_15_x8_1_ x_14_x8_2_ v.
     BVL_EXP_TYPE (Force x_15_x8_1_ x_14_x8_2_) v ⇔
     ∃v2_1 v2_2. v = Conv (SOME (TypeStamp «Force_1» 98 7)) [v2_1; v2_2] ∧ NUM x_15_x8_1_ v2_1 ∧ NUM x_14_x8_2_ v2_2) ∧
  ∀x_17_x9_1_ x_16_x9_2_ v.
    BVL_EXP_TYPE (Op x_17_x9_1_ x_16_x9_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Op» 98 8)) [v1_1; v1_2] ∧ CLOSLANG_OP_TYPE x_17_x9_1_ v1_1 ∧
      LIST_TYPE BVL_EXP_TYPE x_16_x9_2_ v1_2 -/
def BVL_EXP_TYPE : bvl.exp → semanticPrimitives.v → Prop
  | bvl.Var x_1_x1_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Var_1")) 98 0)) [v9_1] ∧ NUM x_1_x1_1_ v9_1
  | bvl.If x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v =>
    ∃ v8_1 v8_2 v8_3,
      v = Conv (some (TypeStamp (implode (lit "If_2")) 98 1)) [v8_1, v8_2, v8_3] ∧
        BVL_EXP_TYPE x_4_x2_1_ v8_1 ∧ BVL_EXP_TYPE x_3_x2_2_ v8_2 ∧ BVL_EXP_TYPE x_2_x2_3_ v8_3
  | bvl.Let x_6_x3_1_ x_5_x3_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Let_1")) 98 2)) [v7_1, v7_2] ∧
        LIST_TYPE BVL_EXP_TYPE x_6_x3_1_ v7_1 ∧ BVL_EXP_TYPE x_5_x3_2_ v7_2
  | bvl.Raise x_7_x4_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Raise_2")) 98 3)) [v6_1] ∧ BVL_EXP_TYPE x_7_x4_1_ v6_1
  | bvl.Handle x_9_x5_1_ x_8_x5_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Handle_1")) 98 4)) [v5_1, v5_2] ∧
        BVL_EXP_TYPE x_9_x5_1_ v5_1 ∧ BVL_EXP_TYPE x_8_x5_2_ v5_2
  | bvl.Tick x_10_x6_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Tick_2")) 98 5)) [v4_1] ∧ BVL_EXP_TYPE x_10_x6_1_ v4_1
  | bvl.Call x_13_x7_1_ x_12_x7_2_ x_11_x7_3_, v =>
    ∃ v3_1 v3_2 v3_3,
      v = Conv (some (TypeStamp (implode (lit "Call_2")) 98 6)) [v3_1, v3_2, v3_3] ∧
        NUM x_13_x7_1_ v3_1 ∧ OPTION_TYPE NUM x_12_x7_2_ v3_2 ∧ LIST_TYPE BVL_EXP_TYPE x_11_x7_3_ v3_3
  | bvl.Force x_15_x8_1_ x_14_x8_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Force_1")) 98 7)) [v2_1, v2_2] ∧ NUM x_15_x8_1_ v2_1 ∧ NUM x_14_x8_2_ v2_2
  | bvl.Op x_17_x9_1_ x_16_x9_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Op")) 98 8)) [v1_1, v1_2] ∧
        CLOSLANG_OP_TYPE x_17_x9_1_ v1_1 ∧ LIST_TYPE BVL_EXP_TYPE x_16_x9_2_ v1_2

/- HOL4: (∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
     BACKEND_COMMON_TRA_TYPE (SourceLoc x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4.
       v = Conv (SOME (TypeStamp «Sourceloc» 76 0)) [v4_1; v4_2; v4_3; v4_4] ∧ NUM x_4_x1_1_ v4_1 ∧ NUM x_3_x1_2_ v4_2 ∧
       NUM x_2_x1_3_ v4_3 ∧ NUM x_1_x1_4_ v4_4) ∧
  (∀x_6_x2_1_ x_5_x2_2_ v.
     BACKEND_COMMON_TRA_TYPE (x_6_x2_1_ ▷ x_5_x2_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Cons» 76 1)) [v3_1; v3_2] ∧ BACKEND_COMMON_TRA_TYPE x_6_x2_1_ v3_1 ∧
       NUM x_5_x2_2_ v3_2) ∧
  (∀x_8_x3_1_ x_7_x3_2_ v.
     BACKEND_COMMON_TRA_TYPE (Union x_8_x3_1_ x_7_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Union» 76 2)) [v2_1; v2_2] ∧ BACKEND_COMMON_TRA_TYPE x_8_x3_1_ v2_1 ∧
       BACKEND_COMMON_TRA_TYPE x_7_x3_2_ v2_2) ∧
  ∀v. BACKEND_COMMON_TRA_TYPE None v ⇔ v = Conv (SOME (TypeStamp «None_1» 76 3)) [] -/
def BACKEND_COMMON_TRA_TYPE : tra → semanticPrimitives.v → Prop
  | SourceLoc x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4,
      v = Conv (some (TypeStamp (implode (lit "Sourceloc")) 76 0)) [v4_1, v4_2, v4_3, v4_4] ∧
        NUM x_4_x1_1_ v4_1 ∧ NUM x_3_x1_2_ v4_2 ∧ NUM x_2_x1_3_ v4_3 ∧ NUM x_1_x1_4_ v4_4
  | backend_common.Cons x_6_x2_1_ x_5_x2_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Cons")) 76 1)) [v3_1, v3_2] ∧
        BACKEND_COMMON_TRA_TYPE x_6_x2_1_ v3_1 ∧ NUM x_5_x2_2_ v3_2
  | backend_common.Union x_8_x3_1_ x_7_x3_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Union")) 76 2)) [v2_1, v2_2] ∧
        BACKEND_COMMON_TRA_TYPE x_8_x3_1_ v2_1 ∧ BACKEND_COMMON_TRA_TYPE x_7_x3_2_ v2_2
  | None, v => v = Conv (some (TypeStamp (implode (lit "None_1")) 76 3)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CLOSLANG_EXP_TYPE (Var x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Var_3» 100 0)) [v11_1; v11_2] ∧ BACKEND_COMMON_TRA_TYPE x_2_x1_1_ v11_1 ∧
       NUM x_1_x1_2_ v11_2) ∧
  (∀x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_ v.
     CLOSLANG_EXP_TYPE (If x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_) v ⇔
     ∃v10_1 v10_2 v10_3 v10_4.
       v = Conv (SOME (TypeStamp «If_4» 100 1)) [v10_1; v10_2; v10_3; v10_4] ∧ BACKEND_COMMON_TRA_TYPE x_6_x2_1_ v10_1 ∧
       CLOSLANG_EXP_TYPE x_5_x2_2_ v10_2 ∧ CLOSLANG_EXP_TYPE x_4_x2_3_ v10_3 ∧ CLOSLANG_EXP_TYPE x_3_x2_4_ v10_4) ∧
  (∀x_9_x3_1_ x_8_x3_2_ x_7_x3_3_ v.
     CLOSLANG_EXP_TYPE (Let x_9_x3_1_ x_8_x3_2_ x_7_x3_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Let_3» 100 2)) [v9_1; v9_2; v9_3] ∧ BACKEND_COMMON_TRA_TYPE x_9_x3_1_ v9_1 ∧
       LIST_TYPE CLOSLANG_EXP_TYPE x_8_x3_2_ v9_2 ∧ CLOSLANG_EXP_TYPE x_7_x3_3_ v9_3) ∧
  (∀x_11_x4_1_ x_10_x4_2_ v.
     CLOSLANG_EXP_TYPE (Raise x_11_x4_1_ x_10_x4_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Raise_4» 100 3)) [v8_1; v8_2] ∧ BACKEND_COMMON_TRA_TYPE x_11_x4_1_ v8_1 ∧
       CLOSLANG_EXP_TYPE x_10_x4_2_ v8_2) ∧
  (∀x_14_x5_1_ x_13_x5_2_ x_12_x5_3_ v.
     CLOSLANG_EXP_TYPE (Handle x_14_x5_1_ x_13_x5_2_ x_12_x5_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «Handle_2» 100 4)) [v7_1; v7_2; v7_3] ∧ BACKEND_COMMON_TRA_TYPE x_14_x5_1_ v7_1 ∧
       CLOSLANG_EXP_TYPE x_13_x5_2_ v7_2 ∧ CLOSLANG_EXP_TYPE x_12_x5_3_ v7_3) ∧
  (∀x_16_x6_1_ x_15_x6_2_ v.
     CLOSLANG_EXP_TYPE (Tick x_16_x6_1_ x_15_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Tick_4» 100 5)) [v6_1; v6_2] ∧ BACKEND_COMMON_TRA_TYPE x_16_x6_1_ v6_1 ∧
       CLOSLANG_EXP_TYPE x_15_x6_2_ v6_2) ∧
  (∀x_20_x7_1_ x_19_x7_2_ x_18_x7_3_ x_17_x7_4_ v.
     CLOSLANG_EXP_TYPE (Call x_20_x7_1_ x_19_x7_2_ x_18_x7_3_ x_17_x7_4_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4.
       v = Conv (SOME (TypeStamp «Call_4» 100 6)) [v5_1; v5_2; v5_3; v5_4] ∧ BACKEND_COMMON_TRA_TYPE x_20_x7_1_ v5_1 ∧
       NUM x_19_x7_2_ v5_2 ∧ NUM x_18_x7_3_ v5_3 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_17_x7_4_ v5_4) ∧
  (∀x_24_x8_1_ x_23_x8_2_ x_22_x8_3_ x_21_x8_4_ v.
     CLOSLANG_EXP_TYPE (App x_24_x8_1_ x_23_x8_2_ x_22_x8_3_ x_21_x8_4_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4.
       v = Conv (SOME (TypeStamp «App_1» 100 7)) [v4_1; v4_2; v4_3; v4_4] ∧ BACKEND_COMMON_TRA_TYPE x_24_x8_1_ v4_1 ∧
       OPTION_TYPE NUM x_23_x8_2_ v4_2 ∧ CLOSLANG_EXP_TYPE x_22_x8_3_ v4_3 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_21_x8_4_ v4_4) ∧
  (∀x_29_x9_1_ x_28_x9_2_ x_27_x9_3_ x_26_x9_4_ x_25_x9_5_ v.
     CLOSLANG_EXP_TYPE (Fn x_29_x9_1_ x_28_x9_2_ x_27_x9_3_ x_26_x9_4_ x_25_x9_5_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4 v3_5.
       v = Conv (SOME (TypeStamp «Fn» 100 8)) [v3_1; v3_2; v3_3; v3_4; v3_5] ∧ STRING_TYPE x_29_x9_1_ v3_1 ∧
       OPTION_TYPE NUM x_28_x9_2_ v3_2 ∧ OPTION_TYPE (LIST_TYPE NUM) x_27_x9_3_ v3_3 ∧ NUM x_26_x9_4_ v3_4 ∧
       CLOSLANG_EXP_TYPE x_25_x9_5_ v3_5) ∧
  (∀x_34_x10_1_ x_33_x10_2_ x_32_x10_3_ x_31_x10_4_ x_30_x10_5_ v.
     CLOSLANG_EXP_TYPE (Letrec x_34_x10_1_ x_33_x10_2_ x_32_x10_3_ x_31_x10_4_ x_30_x10_5_) v ⇔
     ∃v2_1 v2_2 v2_3 v2_4 v2_5.
       v = Conv (SOME (TypeStamp «Letrec_1» 100 9)) [v2_1; v2_2; v2_3; v2_4; v2_5] ∧
       LIST_TYPE STRING_TYPE x_34_x10_1_ v2_1 ∧ OPTION_TYPE NUM x_33_x10_2_ v2_2 ∧
       OPTION_TYPE (LIST_TYPE NUM) x_32_x10_3_ v2_3 ∧ LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE) x_31_x10_4_ v2_4 ∧
       CLOSLANG_EXP_TYPE x_30_x10_5_ v2_5) ∧
  ∀x_37_x11_1_ x_36_x11_2_ x_35_x11_3_ v.
    CLOSLANG_EXP_TYPE (Op x_37_x11_1_ x_36_x11_2_ x_35_x11_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Op_2» 100 10)) [v1_1; v1_2; v1_3] ∧ BACKEND_COMMON_TRA_TYPE x_37_x11_1_ v1_1 ∧
      CLOSLANG_OP_TYPE x_36_x11_2_ v1_2 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_35_x11_3_ v1_3 -/
def CLOSLANG_EXP_TYPE : closLang.exp → semanticPrimitives.v → Prop
  | closLang.Var x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v11_1 v11_2,
      v = Conv (some (TypeStamp (implode (lit "Var_3")) 100 0)) [v11_1, v11_2] ∧
        BACKEND_COMMON_TRA_TYPE x_2_x1_1_ v11_1 ∧ NUM x_1_x1_2_ v11_2
  | closLang.If x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_, v =>
    ∃ v10_1 v10_2 v10_3 v10_4,
      v = Conv (some (TypeStamp (implode (lit "If_4")) 100 1)) [v10_1, v10_2, v10_3, v10_4] ∧
        BACKEND_COMMON_TRA_TYPE x_6_x2_1_ v10_1 ∧
          CLOSLANG_EXP_TYPE x_5_x2_2_ v10_2 ∧ CLOSLANG_EXP_TYPE x_4_x2_3_ v10_3 ∧ CLOSLANG_EXP_TYPE x_3_x2_4_ v10_4
  | closLang.Let x_9_x3_1_ x_8_x3_2_ x_7_x3_3_, v =>
    ∃ v9_1 v9_2 v9_3,
      v = Conv (some (TypeStamp (implode (lit "Let_3")) 100 2)) [v9_1, v9_2, v9_3] ∧
        BACKEND_COMMON_TRA_TYPE x_9_x3_1_ v9_1 ∧
          LIST_TYPE CLOSLANG_EXP_TYPE x_8_x3_2_ v9_2 ∧ CLOSLANG_EXP_TYPE x_7_x3_3_ v9_3
  | closLang.Raise x_11_x4_1_ x_10_x4_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Raise_4")) 100 3)) [v8_1, v8_2] ∧
        BACKEND_COMMON_TRA_TYPE x_11_x4_1_ v8_1 ∧ CLOSLANG_EXP_TYPE x_10_x4_2_ v8_2
  | closLang.Handle x_14_x5_1_ x_13_x5_2_ x_12_x5_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "Handle_2")) 100 4)) [v7_1, v7_2, v7_3] ∧
        BACKEND_COMMON_TRA_TYPE x_14_x5_1_ v7_1 ∧ CLOSLANG_EXP_TYPE x_13_x5_2_ v7_2 ∧ CLOSLANG_EXP_TYPE x_12_x5_3_ v7_3
  | closLang.Tick x_16_x6_1_ x_15_x6_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Tick_4")) 100 5)) [v6_1, v6_2] ∧
        BACKEND_COMMON_TRA_TYPE x_16_x6_1_ v6_1 ∧ CLOSLANG_EXP_TYPE x_15_x6_2_ v6_2
  | closLang.Call x_20_x7_1_ x_19_x7_2_ x_18_x7_3_ x_17_x7_4_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4,
      v = Conv (some (TypeStamp (implode (lit "Call_4")) 100 6)) [v5_1, v5_2, v5_3, v5_4] ∧
        BACKEND_COMMON_TRA_TYPE x_20_x7_1_ v5_1 ∧
          NUM x_19_x7_2_ v5_2 ∧ NUM x_18_x7_3_ v5_3 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_17_x7_4_ v5_4
  | App x_24_x8_1_ x_23_x8_2_ x_22_x8_3_ x_21_x8_4_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4,
      v = Conv (some (TypeStamp (implode (lit "App_1")) 100 7)) [v4_1, v4_2, v4_3, v4_4] ∧
        BACKEND_COMMON_TRA_TYPE x_24_x8_1_ v4_1 ∧
          OPTION_TYPE NUM x_23_x8_2_ v4_2 ∧
            CLOSLANG_EXP_TYPE x_22_x8_3_ v4_3 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_21_x8_4_ v4_4
  | Fn x_29_x9_1_ x_28_x9_2_ x_27_x9_3_ x_26_x9_4_ x_25_x9_5_, v =>
    ∃ v3_1 v3_2 v3_3 v3_4 v3_5,
      v = Conv (some (TypeStamp (implode (lit "Fn")) 100 8)) [v3_1, v3_2, v3_3, v3_4, v3_5] ∧
        STRING_TYPE x_29_x9_1_ v3_1 ∧
          OPTION_TYPE NUM x_28_x9_2_ v3_2 ∧
            OPTION_TYPE (LIST_TYPE NUM) x_27_x9_3_ v3_3 ∧ NUM x_26_x9_4_ v3_4 ∧ CLOSLANG_EXP_TYPE x_25_x9_5_ v3_5
  | Letrec x_34_x10_1_ x_33_x10_2_ x_32_x10_3_ x_31_x10_4_ x_30_x10_5_, v =>
    ∃ v2_1 v2_2 v2_3 v2_4 v2_5,
      v = Conv (some (TypeStamp (implode (lit "Letrec_1")) 100 9)) [v2_1, v2_2, v2_3, v2_4, v2_5] ∧
        LIST_TYPE STRING_TYPE x_34_x10_1_ v2_1 ∧
          OPTION_TYPE NUM x_33_x10_2_ v2_2 ∧
            OPTION_TYPE (LIST_TYPE NUM) x_32_x10_3_ v2_3 ∧
              LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE) x_31_x10_4_ v2_4 ∧ CLOSLANG_EXP_TYPE x_30_x10_5_ v2_5
  | closLang.Op x_37_x11_1_ x_36_x11_2_ x_35_x11_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Op_2")) 100 10)) [v1_1, v1_2, v1_3] ∧
        BACKEND_COMMON_TRA_TYPE x_37_x11_1_ v1_1 ∧
          CLOSLANG_OP_TYPE x_36_x11_2_ v1_2 ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_35_x11_3_ v1_3
  termination_by x _ => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀n l. CLOSLANG_CONST_PART_v (Con n l) = Conv (SOME (TypeStamp «Con_1» 83 0)) [NUM_v n; LIST_v NUM_v l]) ∧
  (∀i. CLOSLANG_CONST_PART_v (Int i) = Conv (SOME (TypeStamp «Int_1» 83 1)) [INT_v i]) ∧
  (∀m. CLOSLANG_CONST_PART_v (Str m) = Conv (SOME (TypeStamp «Str» 83 2)) [STRING_v m]) ∧
  ∀c. CLOSLANG_CONST_PART_v (W64 c) = Conv (SOME (TypeStamp «W64» 83 3)) [WORD_v c] -/
def CLOSLANG_CONST_PART_v : const_part → v
  | Con n l => Conv (some (TypeStamp (implode (lit "Con_1")) 83 0)) [NUM_v n, LIST_v NUM_v l]
  | const_part.Int i => Conv (some (TypeStamp (implode (lit "Int_1")) 83 1)) [INT_v i]
  | Str m => Conv (some (TypeStamp (implode (lit "Str")) 83 2)) [STRING_v m]
  | W64 c => Conv (some (TypeStamp (implode (lit "W64")) 83 3)) [WORD_v c]

/- HOL4: (∀n l. CLOSLANG_CONST_v (ConstCons n l) = Conv (SOME (TypeStamp «Constcons» 84 0)) [NUM_v n; CLOSLANG_CONST_v_aux_1 l]) ∧
  (∀i. CLOSLANG_CONST_v (ConstInt i) = Conv (SOME (TypeStamp «Constint» 84 1)) [INT_v i]) ∧
  (∀m. CLOSLANG_CONST_v (ConstStr m) = Conv (SOME (TypeStamp «Conststr» 84 2)) [STRING_v m]) ∧
  (∀c. CLOSLANG_CONST_v (ConstWord64 c) = Conv (SOME (TypeStamp «Constword64» 84 3)) [WORD_v c]) ∧
  CLOSLANG_CONST_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. CLOSLANG_CONST_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [CLOSLANG_CONST_v h; CLOSLANG_CONST_v_aux_1 t] -/
mutual
def CLOSLANG_CONST_v : const → v
  | ConstCons n l =>
    Conv (some (TypeStamp (implode (lit "Constcons")) 84 0)) [NUM_v n, CLOSLANG_CONST_v_aux_1 l]
  | ConstInt i => Conv (some (TypeStamp (implode (lit "Constint")) 84 1)) [INT_v i]
  | ConstStr m => Conv (some (TypeStamp (implode (lit "Conststr")) 84 2)) [STRING_v m]
  | ConstWord64 c => Conv (some (TypeStamp (implode (lit "Constword64")) 84 3)) [WORD_v c]
def CLOSLANG_CONST_v_aux_1 : List const → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t =>
    Conv (some (TypeStamp (implode (lit "::")) 1 1)) [CLOSLANG_CONST_v h, CLOSLANG_CONST_v_aux_1 t]
end

/- HOL4: (∀n. CLOSLANG_BLOCK_OP_v (Cons n) = Conv (SOME (TypeStamp «Cons_1» 85 0)) [NUM_v n]) ∧
  (∀n. CLOSLANG_BLOCK_OP_v (ElemAt n) = Conv (SOME (TypeStamp «Elemat» 85 1)) [NUM_v n]) ∧
  (∀n n0. CLOSLANG_BLOCK_OP_v (TagLenEq n n0) = Conv (SOME (TypeStamp «Tagleneq_1» 85 2)) [NUM_v n; NUM_v n0]) ∧
  (∀n. CLOSLANG_BLOCK_OP_v (LenEq n) = Conv (SOME (TypeStamp «Leneq_1» 85 3)) [NUM_v n]) ∧
  (∀n. CLOSLANG_BLOCK_OP_v (TagEq n) = Conv (SOME (TypeStamp «Tageq» 85 4)) [NUM_v n]) ∧
  CLOSLANG_BLOCK_OP_v LengthBlock = Conv (SOME (TypeStamp «Lengthblock» 85 5)) [] ∧
  (∀t. CLOSLANG_BLOCK_OP_v (BoolTest t) = Conv (SOME (TypeStamp «Booltest» 85 6)) [TEST_v t]) ∧
  CLOSLANG_BLOCK_OP_v BoolNot = Conv (SOME (TypeStamp «Boolnot» 85 7)) [] ∧
  CLOSLANG_BLOCK_OP_v BoundsCheckBlock = Conv (SOME (TypeStamp «Boundscheckblock» 85 8)) [] ∧
  (∀n. CLOSLANG_BLOCK_OP_v (ConsExtend n) = Conv (SOME (TypeStamp «Consextend» 85 9)) [NUM_v n]) ∧
  (∀n. CLOSLANG_BLOCK_OP_v (FromList n) = Conv (SOME (TypeStamp «Fromlist» 85 10)) [NUM_v n]) ∧
  CLOSLANG_BLOCK_OP_v ListAppend = Conv (SOME (TypeStamp «Listappend» 85 11)) [] ∧
  (∀c. CLOSLANG_BLOCK_OP_v (Constant c) = Conv (SOME (TypeStamp «Constant» 85 12)) [CLOSLANG_CONST_v c]) ∧
  CLOSLANG_BLOCK_OP_v Equal = Conv (SOME (TypeStamp «Equal_2» 85 13)) [] ∧
  CLOSLANG_BLOCK_OP_v PolyCompare = Conv (SOME (TypeStamp «Polycompare» 85 14)) [] ∧
  CLOSLANG_BLOCK_OP_v PtrEqual = Conv (SOME (TypeStamp «Ptrequal» 85 15)) [] ∧
  (∀c. CLOSLANG_BLOCK_OP_v (EqualConst c) = Conv (SOME (TypeStamp «Equalconst» 85 16)) [CLOSLANG_CONST_PART_v c]) ∧
  ∀l. CLOSLANG_BLOCK_OP_v (Build l) = Conv (SOME (TypeStamp «Build» 85 17)) [LIST_v CLOSLANG_CONST_PART_v l] -/
def CLOSLANG_BLOCK_OP_v : block_op → v
  | closLang.Cons n => Conv (some (TypeStamp (implode (lit "Cons_1")) 85 0)) [NUM_v n]
  | ElemAt n => Conv (some (TypeStamp (implode (lit "Elemat")) 85 1)) [NUM_v n]
  | TagLenEq n n0 => Conv (some (TypeStamp (implode (lit "Tagleneq_1")) 85 2)) [NUM_v n, NUM_v n0]
  | LenEq n => Conv (some (TypeStamp (implode (lit "Leneq_1")) 85 3)) [NUM_v n]
  | TagEq n => Conv (some (TypeStamp (implode (lit "Tageq")) 85 4)) [NUM_v n]
  | LengthBlock => Conv (some (TypeStamp (implode (lit "Lengthblock")) 85 5)) []
  | BoolTest t => Conv (some (TypeStamp (implode (lit "Booltest")) 85 6)) [TEST_v t]
  | BoolNot => Conv (some (TypeStamp (implode (lit "Boolnot")) 85 7)) []
  | BoundsCheckBlock => Conv (some (TypeStamp (implode (lit "Boundscheckblock")) 85 8)) []
  | ConsExtend n => Conv (some (TypeStamp (implode (lit "Consextend")) 85 9)) [NUM_v n]
  | FromList n => Conv (some (TypeStamp (implode (lit "Fromlist")) 85 10)) [NUM_v n]
  | ListAppend => Conv (some (TypeStamp (implode (lit "Listappend")) 85 11)) []
  | Constant c => Conv (some (TypeStamp (implode (lit "Constant")) 85 12)) [CLOSLANG_CONST_v c]
  | closLang.Equal => Conv (some (TypeStamp (implode (lit "Equal_2")) 85 13)) []
  | PolyCompare => Conv (some (TypeStamp (implode (lit "Polycompare")) 85 14)) []
  | PtrEqual => Conv (some (TypeStamp (implode (lit "Ptrequal")) 85 15)) []
  | EqualConst c => Conv (some (TypeStamp (implode (lit "Equalconst")) 85 16)) [CLOSLANG_CONST_PART_v c]
  | Build l => Conv (some (TypeStamp (implode (lit "Build")) 85 17)) [LIST_v CLOSLANG_CONST_PART_v l]

/- HOL4: (∀n. CLOSLANG_GLOB_OP_v (Global n) = Conv (SOME (TypeStamp «Global» 82 0)) [NUM_v n]) ∧
  (∀n. CLOSLANG_GLOB_OP_v (SetGlobal n) = Conv (SOME (TypeStamp «Setglobal» 82 1)) [NUM_v n]) ∧
  CLOSLANG_GLOB_OP_v AllocGlobal = Conv (SOME (TypeStamp «Allocglobal» 82 2)) [] ∧
  CLOSLANG_GLOB_OP_v GlobalsPtr = Conv (SOME (TypeStamp «Globalsptr» 82 3)) [] ∧
  CLOSLANG_GLOB_OP_v SetGlobalsPtr = Conv (SOME (TypeStamp «Setglobalsptr» 82 4)) [] -/
def CLOSLANG_GLOB_OP_v : glob_op → v
  | Global n => Conv (some (TypeStamp (implode (lit "Global")) 82 0)) [NUM_v n]
  | SetGlobal n => Conv (some (TypeStamp (implode (lit "Setglobal")) 82 1)) [NUM_v n]
  | AllocGlobal => Conv (some (TypeStamp (implode (lit "Allocglobal")) 82 2)) []
  | GlobalsPtr => Conv (some (TypeStamp (implode (lit "Globalsptr")) 82 3)) []
  | SetGlobalsPtr => Conv (some (TypeStamp (implode (lit "Setglobalsptr")) 82 4)) []

/- HOL4: BACKEND_COMMON_SMALLNUM_OP_v SmallAdd = Conv (SOME (TypeStamp «Smalladd» 92 0)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallDiv = Conv (SOME (TypeStamp «Smalldiv» 92 3)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallEqual = Conv (SOME (TypeStamp «Smallequal» 92 9)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallGreater = Conv (SOME (TypeStamp «Smallgreater» 92 7)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallGreaterEq = Conv (SOME (TypeStamp «Smallgreatereq» 92 8)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallLess = Conv (SOME (TypeStamp «Smallless» 92 5)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallLessEq = Conv (SOME (TypeStamp «Smalllesseq» 92 6)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallMod = Conv (SOME (TypeStamp «Smallmod» 92 4)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallMult = Conv (SOME (TypeStamp «Smallmult» 92 2)) [] ∧
  BACKEND_COMMON_SMALLNUM_OP_v SmallSub = Conv (SOME (TypeStamp «Smallsub» 92 1)) [] -/
def BACKEND_COMMON_SMALLNUM_OP_v : smallnum_op → v
  | SmallAdd => Conv (some (TypeStamp (implode (lit "Smalladd")) 92 0)) []
  | SmallDiv => Conv (some (TypeStamp (implode (lit "Smalldiv")) 92 3)) []
  | SmallEqual => Conv (some (TypeStamp (implode (lit "Smallequal")) 92 9)) []
  | SmallGreater => Conv (some (TypeStamp (implode (lit "Smallgreater")) 92 7)) []
  | SmallGreaterEq => Conv (some (TypeStamp (implode (lit "Smallgreatereq")) 92 8)) []
  | SmallLess => Conv (some (TypeStamp (implode (lit "Smallless")) 92 5)) []
  | SmallLessEq => Conv (some (TypeStamp (implode (lit "Smalllesseq")) 92 6)) []
  | SmallMod => Conv (some (TypeStamp (implode (lit "Smallmod")) 92 4)) []
  | SmallMult => Conv (some (TypeStamp (implode (lit "Smallmult")) 92 2)) []
  | SmallSub => Conv (some (TypeStamp (implode (lit "Smallsub")) 92 1)) []

/- HOL4: (∀i. CLOSLANG_INT_OP_v (Const i) = Conv (SOME (TypeStamp «Const_2» 93 0)) [INT_v i]) ∧
  CLOSLANG_INT_OP_v Add = Conv (SOME (TypeStamp «Add_2» 93 1)) [] ∧
  CLOSLANG_INT_OP_v Sub = Conv (SOME (TypeStamp «Sub_2» 93 2)) [] ∧
  CLOSLANG_INT_OP_v Mult = Conv (SOME (TypeStamp «Mult» 93 3)) [] ∧
  CLOSLANG_INT_OP_v Div = Conv (SOME (TypeStamp «Div_2» 93 4)) [] ∧
  CLOSLANG_INT_OP_v Mod = Conv (SOME (TypeStamp «Mod» 93 5)) [] ∧
  CLOSLANG_INT_OP_v Less = Conv (SOME (TypeStamp «Less_2» 93 6)) [] ∧
  CLOSLANG_INT_OP_v LessEq = Conv (SOME (TypeStamp «Lesseq» 93 7)) [] ∧
  CLOSLANG_INT_OP_v Greater = Conv (SOME (TypeStamp «Greater_1» 93 8)) [] ∧
  CLOSLANG_INT_OP_v GreaterEq = Conv (SOME (TypeStamp «Greatereq» 93 9)) [] ∧
  (∀b. CLOSLANG_INT_OP_v (IsSmallnum b) = Conv (SOME (TypeStamp «Issmallnum» 93 10)) [BOOL_v b]) ∧
  ∀s. CLOSLANG_INT_OP_v (Smallnum s) = Conv (SOME (TypeStamp «Smallnum» 93 11)) [BACKEND_COMMON_SMALLNUM_OP_v s] -/
def CLOSLANG_INT_OP_v : int_op → v
  | Const i => Conv (some (TypeStamp (implode (lit "Const_2")) 93 0)) [INT_v i]
  | int_op.Add => Conv (some (TypeStamp (implode (lit "Add_2")) 93 1)) []
  | int_op.Sub => Conv (some (TypeStamp (implode (lit "Sub_2")) 93 2)) []
  | Mult => Conv (some (TypeStamp (implode (lit "Mult")) 93 3)) []
  | int_op.Div => Conv (some (TypeStamp (implode (lit "Div_2")) 93 4)) []
  | int_op.Mod => Conv (some (TypeStamp (implode (lit "Mod")) 93 5)) []
  | closLang.Less => Conv (some (TypeStamp (implode (lit "Less_2")) 93 6)) []
  | LessEq => Conv (some (TypeStamp (implode (lit "Lesseq")) 93 7)) []
  | closLang.Greater => Conv (some (TypeStamp (implode (lit "Greater_1")) 93 8)) []
  | GreaterEq => Conv (some (TypeStamp (implode (lit "Greatereq")) 93 9)) []
  | IsSmallnum b => Conv (some (TypeStamp (implode (lit "Issmallnum")) 93 10)) [BOOL_v b]
  | Smallnum s => Conv (some (TypeStamp (implode (lit "Smallnum")) 93 11)) [BACKEND_COMMON_SMALLNUM_OP_v s]

/- HOL4: CLOSLANG_MEM_OP_v Ref = Conv (SOME (TypeStamp «Ref» 81 0)) [] ∧
  CLOSLANG_MEM_OP_v Update = Conv (SOME (TypeStamp «Update» 81 1)) [] ∧
  CLOSLANG_MEM_OP_v El = Conv (SOME (TypeStamp «El_1» 81 2)) [] ∧
  CLOSLANG_MEM_OP_v Length = Conv (SOME (TypeStamp «Length» 81 3)) [] ∧
  CLOSLANG_MEM_OP_v LengthByte = Conv (SOME (TypeStamp «Lengthbyte» 81 4)) [] ∧
  (∀b. CLOSLANG_MEM_OP_v (RefByte b) = Conv (SOME (TypeStamp «Refbyte» 81 5)) [BOOL_v b]) ∧
  CLOSLANG_MEM_OP_v RefArray = Conv (SOME (TypeStamp «Refarray» 81 6)) [] ∧
  (∀b. CLOSLANG_MEM_OP_v (ScanByte b) = Conv (SOME (TypeStamp «Scanbyte» 81 7)) [BOOL_v b]) ∧
  CLOSLANG_MEM_OP_v DerefByte = Conv (SOME (TypeStamp «Derefbyte» 81 8)) [] ∧
  CLOSLANG_MEM_OP_v UpdateByte = Conv (SOME (TypeStamp «Updatebyte» 81 9)) [] ∧
  CLOSLANG_MEM_OP_v DerefBit = Conv (SOME (TypeStamp «Derefbit» 81 10)) [] ∧
  CLOSLANG_MEM_OP_v UpdateBit = Conv (SOME (TypeStamp «Updatebit» 81 11)) [] ∧
  CLOSLANG_MEM_OP_v ConcatByteVec = Conv (SOME (TypeStamp «Concatbytevec» 81 12)) [] ∧
  (∀b. CLOSLANG_MEM_OP_v (CopyWord b) = Conv (SOME (TypeStamp «Copyword» 81 13)) [BOOL_v b]) ∧
  (∀b. CLOSLANG_MEM_OP_v (CopyByte b) = Conv (SOME (TypeStamp «Copybyte» 81 14)) [BOOL_v b]) ∧
  CLOSLANG_MEM_OP_v FromListByte = Conv (SOME (TypeStamp «Fromlistbyte» 81 15)) [] ∧
  CLOSLANG_MEM_OP_v ToListByte = Conv (SOME (TypeStamp «Tolistbyte» 81 16)) [] ∧
  CLOSLANG_MEM_OP_v LengthByteVec = Conv (SOME (TypeStamp «Lengthbytevec» 81 17)) [] ∧
  CLOSLANG_MEM_OP_v DerefByteVec = Conv (SOME (TypeStamp «Derefbytevec» 81 18)) [] ∧
  (∀b $o. CLOSLANG_MEM_OP_v (StringCmp b $o) = Conv (SOME (TypeStamp «Stringcmp» 81 19)) [BOOL_v b; OPB_v $o]) ∧
  CLOSLANG_MEM_OP_v XorByte = Conv (SOME (TypeStamp «Xorbyte» 81 20)) [] ∧
  CLOSLANG_MEM_OP_v BoundsCheckArray = Conv (SOME (TypeStamp «Boundscheckarray» 81 21)) [] ∧
  CLOSLANG_MEM_OP_v BoundsCheckBit = Conv (SOME (TypeStamp «Boundscheckbit» 81 22)) [] ∧
  (∀b. CLOSLANG_MEM_OP_v (BoundsCheckByte b) = Conv (SOME (TypeStamp «Boundscheckbyte» 81 23)) [BOOL_v b]) ∧
  (∀n n0. CLOSLANG_MEM_OP_v (MutCons n n0) = Conv (SOME (TypeStamp «Mutcons» 81 24)) [NUM_v n; NUM_v n0]) ∧
  CLOSLANG_MEM_OP_v UpdateCons = Conv (SOME (TypeStamp «Updatecons» 81 25)) [] ∧
  CLOSLANG_MEM_OP_v FinaliseCons = Conv (SOME (TypeStamp «Finalisecons» 81 26)) [] ∧
  CLOSLANG_MEM_OP_v ConfigGC = Conv (SOME (TypeStamp «Configgc» 81 27)) [] -/
def CLOSLANG_MEM_OP_v : mem_op → v
  | Ref => Conv (some (TypeStamp (implode (lit "Ref")) 81 0)) []
  | Update => Conv (some (TypeStamp (implode (lit "Update")) 81 1)) []
  | El => Conv (some (TypeStamp (implode (lit "El_1")) 81 2)) []
  | Length => Conv (some (TypeStamp (implode (lit "Length")) 81 3)) []
  | LengthByte => Conv (some (TypeStamp (implode (lit "Lengthbyte")) 81 4)) []
  | RefByte b => Conv (some (TypeStamp (implode (lit "Refbyte")) 81 5)) [BOOL_v b]
  | RefArray => Conv (some (TypeStamp (implode (lit "Refarray")) 81 6)) []
  | ScanByte b => Conv (some (TypeStamp (implode (lit "Scanbyte")) 81 7)) [BOOL_v b]
  | DerefByte => Conv (some (TypeStamp (implode (lit "Derefbyte")) 81 8)) []
  | UpdateByte => Conv (some (TypeStamp (implode (lit "Updatebyte")) 81 9)) []
  | DerefBit => Conv (some (TypeStamp (implode (lit "Derefbit")) 81 10)) []
  | UpdateBit => Conv (some (TypeStamp (implode (lit "Updatebit")) 81 11)) []
  | ConcatByteVec => Conv (some (TypeStamp (implode (lit "Concatbytevec")) 81 12)) []
  | CopyWord b => Conv (some (TypeStamp (implode (lit "Copyword")) 81 13)) [BOOL_v b]
  | CopyByte b => Conv (some (TypeStamp (implode (lit "Copybyte")) 81 14)) [BOOL_v b]
  | FromListByte => Conv (some (TypeStamp (implode (lit "Fromlistbyte")) 81 15)) []
  | ToListByte => Conv (some (TypeStamp (implode (lit "Tolistbyte")) 81 16)) []
  | LengthByteVec => Conv (some (TypeStamp (implode (lit "Lengthbytevec")) 81 17)) []
  | DerefByteVec => Conv (some (TypeStamp (implode (lit "Derefbytevec")) 81 18)) []
  | StringCmp b o => Conv (some (TypeStamp (implode (lit "Stringcmp")) 81 19)) [BOOL_v b, OPB_v o]
  | XorByte => Conv (some (TypeStamp (implode (lit "Xorbyte")) 81 20)) []
  | BoundsCheckArray => Conv (some (TypeStamp (implode (lit "Boundscheckarray")) 81 21)) []
  | BoundsCheckBit => Conv (some (TypeStamp (implode (lit "Boundscheckbit")) 81 22)) []
  | BoundsCheckByte b => Conv (some (TypeStamp (implode (lit "Boundscheckbyte")) 81 23)) [BOOL_v b]
  | MutCons n n0 => Conv (some (TypeStamp (implode (lit "Mutcons")) 81 24)) [NUM_v n, NUM_v n0]
  | UpdateCons => Conv (some (TypeStamp (implode (lit "Updatecons")) 81 25)) []
  | FinaliseCons => Conv (some (TypeStamp (implode (lit "Finalisecons")) 81 26)) []
  | ConfigGC => Conv (some (TypeStamp (implode (lit "Configgc")) 81 27)) []

/- HOL4: BACKEND_COMMON_OPW_v Add = Conv (SOME (TypeStamp «Add_1» 90 3)) [] ∧
  BACKEND_COMMON_OPW_v Andw = Conv (SOME (TypeStamp «Andw» 90 0)) [] ∧
  BACKEND_COMMON_OPW_v Orw = Conv (SOME (TypeStamp «Orw» 90 1)) [] ∧
  BACKEND_COMMON_OPW_v Sub = Conv (SOME (TypeStamp «Sub_1» 90 4)) [] ∧
  BACKEND_COMMON_OPW_v Xor = Conv (SOME (TypeStamp «Xor_1» 90 2)) [] -/
def BACKEND_COMMON_OPW_v : opw → v
  | backend_common.Add => Conv (some (TypeStamp (implode (lit "Add_1")) 90 3)) []
  | Andw => Conv (some (TypeStamp (implode (lit "Andw")) 90 0)) []
  | Orw => Conv (some (TypeStamp (implode (lit "Orw")) 90 1)) []
  | backend_common.Sub => Conv (some (TypeStamp (implode (lit "Sub_1")) 90 4)) []
  | Xor => Conv (some (TypeStamp (implode (lit "Xor_1")) 90 2)) []

/- HOL4: FPSEM_FP_BOP_v FP_Add = Conv (SOME (TypeStamp «Fp_add» 87 0)) [] ∧
  FPSEM_FP_BOP_v FP_Div = Conv (SOME (TypeStamp «Fp_div» 87 3)) [] ∧
  FPSEM_FP_BOP_v FP_Mul = Conv (SOME (TypeStamp «Fp_mul» 87 2)) [] ∧
  FPSEM_FP_BOP_v FP_Sub = Conv (SOME (TypeStamp «Fp_sub» 87 1)) [] -/
def FPSEM_FP_BOP_v : fp_bop → v
  | FP_Add => Conv (some (TypeStamp (implode (lit "Fp_add")) 87 0)) []
  | FP_Div => Conv (some (TypeStamp (implode (lit "Fp_div")) 87 3)) []
  | FP_Mul => Conv (some (TypeStamp (implode (lit "Fp_mul")) 87 2)) []
  | FP_Sub => Conv (some (TypeStamp (implode (lit "Fp_sub")) 87 1)) []

/- HOL4: FPSEM_FP_CMP_v FP_Equal = Conv (SOME (TypeStamp «Fp_equal» 89 4)) [] ∧
  FPSEM_FP_CMP_v FP_Greater = Conv (SOME (TypeStamp «Fp_greater» 89 2)) [] ∧
  FPSEM_FP_CMP_v FP_GreaterEqual = Conv (SOME (TypeStamp «Fp_greaterequal» 89 3)) [] ∧
  FPSEM_FP_CMP_v FP_Less = Conv (SOME (TypeStamp «Fp_less» 89 0)) [] ∧
  FPSEM_FP_CMP_v FP_LessEqual = Conv (SOME (TypeStamp «Fp_lessequal» 89 1)) [] -/
def FPSEM_FP_CMP_v : fp_cmp_t → v
  | FP_Equal => Conv (some (TypeStamp (implode (lit "Fp_equal")) 89 4)) []
  | FP_Greater => Conv (some (TypeStamp (implode (lit "Fp_greater")) 89 2)) []
  | FP_GreaterEqual => Conv (some (TypeStamp (implode (lit "Fp_greaterequal")) 89 3)) []
  | FP_Less => Conv (some (TypeStamp (implode (lit "Fp_less")) 89 0)) []
  | FP_LessEqual => Conv (some (TypeStamp (implode (lit "Fp_lessequal")) 89 1)) []

/- HOL4: FPSEM_FP_TOP_v FP_Fma = Conv (SOME (TypeStamp «Fp_fma» 86 0)) [] -/
def FPSEM_FP_TOP_v : fp_top → v
  | FP_Fma => Conv (some (TypeStamp (implode (lit "Fp_fma")) 86 0)) []

/- HOL4: FPSEM_FP_UOP_v FP_Abs = Conv (SOME (TypeStamp «Fp_abs» 88 0)) [] ∧
  FPSEM_FP_UOP_v FP_Neg = Conv (SOME (TypeStamp «Fp_neg» 88 1)) [] ∧
  FPSEM_FP_UOP_v FP_Sqrt = Conv (SOME (TypeStamp «Fp_sqrt» 88 2)) [] -/
def FPSEM_FP_UOP_v : fp_uop → v
  | FP_Abs => Conv (some (TypeStamp (implode (lit "Fp_abs")) 88 0)) []
  | FP_Neg => Conv (some (TypeStamp (implode (lit "Fp_neg")) 88 1)) []
  | FP_Sqrt => Conv (some (TypeStamp (implode (lit "Fp_sqrt")) 88 2)) []

/- HOL4: (∀w $o.
     CLOSLANG_WORD_OP_v (WordOpw w $o) = Conv (SOME (TypeStamp «Wordopw» 91 0)) [WORD_SIZE_v w; BACKEND_COMMON_OPW_v $o]) ∧
  (∀w s n.
     CLOSLANG_WORD_OP_v (WordShift w s n) = Conv (SOME (TypeStamp «Wordshift» 91 1)) [WORD_SIZE_v w; SHIFT_v s; NUM_v n]) ∧
  (∀w s. CLOSLANG_WORD_OP_v (WordShiftVar w s) = Conv (SOME (TypeStamp «Wordshiftvar» 91 2)) [WORD_SIZE_v w; SHIFT_v s]) ∧
  (∀w t. CLOSLANG_WORD_OP_v (WordTest w t) = Conv (SOME (TypeStamp «Wordtest» 91 3)) [WORD_SIZE_v w; TEST_v t]) ∧
  CLOSLANG_WORD_OP_v WordFromInt = Conv (SOME (TypeStamp «Wordfromint» 91 4)) [] ∧
  CLOSLANG_WORD_OP_v WordToInt = Conv (SOME (TypeStamp «Wordtoint» 91 5)) [] ∧
  (∀b. CLOSLANG_WORD_OP_v (WordFromWord b) = Conv (SOME (TypeStamp «Wordfromword» 91 6)) [BOOL_v b]) ∧
  (∀f. CLOSLANG_WORD_OP_v (FP_cmp f) = Conv (SOME (TypeStamp «Fp_cmp» 91 7)) [FPSEM_FP_CMP_v f]) ∧
  (∀f. CLOSLANG_WORD_OP_v (FP_uop f) = Conv (SOME (TypeStamp «Fp_uop» 91 8)) [FPSEM_FP_UOP_v f]) ∧
  (∀f. CLOSLANG_WORD_OP_v (FP_bop f) = Conv (SOME (TypeStamp «Fp_bop» 91 9)) [FPSEM_FP_BOP_v f]) ∧
  ∀f. CLOSLANG_WORD_OP_v (FP_top f) = Conv (SOME (TypeStamp «Fp_top» 91 10)) [FPSEM_FP_TOP_v f] -/
def CLOSLANG_WORD_OP_v : word_op → v
  | WordOpw w o =>
    Conv (some (TypeStamp (implode (lit "Wordopw")) 91 0)) [WORD_SIZE_v w, BACKEND_COMMON_OPW_v o]
  | WordShift w s n =>
    Conv (some (TypeStamp (implode (lit "Wordshift")) 91 1)) [WORD_SIZE_v w, SHIFT_v s, NUM_v n]
  | WordShiftVar w s =>
    Conv (some (TypeStamp (implode (lit "Wordshiftvar")) 91 2)) [WORD_SIZE_v w, SHIFT_v s]
  | WordTest w t => Conv (some (TypeStamp (implode (lit "Wordtest")) 91 3)) [WORD_SIZE_v w, TEST_v t]
  | WordFromInt => Conv (some (TypeStamp (implode (lit "Wordfromint")) 91 4)) []
  | WordToInt => Conv (some (TypeStamp (implode (lit "Wordtoint")) 91 5)) []
  | WordFromWord b => Conv (some (TypeStamp (implode (lit "Wordfromword")) 91 6)) [BOOL_v b]
  | FP_cmp f => Conv (some (TypeStamp (implode (lit "Fp_cmp")) 91 7)) [FPSEM_FP_CMP_v f]
  | FP_uop f => Conv (some (TypeStamp (implode (lit "Fp_uop")) 91 8)) [FPSEM_FP_UOP_v f]
  | FP_bop f => Conv (some (TypeStamp (implode (lit "Fp_bop")) 91 9)) [FPSEM_FP_BOP_v f]
  | FP_top f => Conv (some (TypeStamp (implode (lit "Fp_top")) 91 10)) [FPSEM_FP_TOP_v f]

/- HOL4: (∀n. CLOSLANG_OP_v (Label n) = Conv (SOME (TypeStamp «Label» 94 0)) [NUM_v n]) ∧
  (∀m. CLOSLANG_OP_v (FFI m) = Conv (SOME (TypeStamp «Ffi» 94 1)) [STRING_v m]) ∧
  (∀i. CLOSLANG_OP_v (IntOp i) = Conv (SOME (TypeStamp «Intop» 94 2)) [CLOSLANG_INT_OP_v i]) ∧
  (∀w. CLOSLANG_OP_v (WordOp w) = Conv (SOME (TypeStamp «Wordop» 94 3)) [CLOSLANG_WORD_OP_v w]) ∧
  (∀b. CLOSLANG_OP_v (BlockOp b) = Conv (SOME (TypeStamp «Blockop» 94 4)) [CLOSLANG_BLOCK_OP_v b]) ∧
  (∀g. CLOSLANG_OP_v (GlobOp g) = Conv (SOME (TypeStamp «Globop» 94 5)) [CLOSLANG_GLOB_OP_v g]) ∧
  (∀m. CLOSLANG_OP_v (MemOp m) = Conv (SOME (TypeStamp «Memop» 94 6)) [CLOSLANG_MEM_OP_v m]) ∧
  CLOSLANG_OP_v Install = Conv (SOME (TypeStamp «Install» 94 7)) [] ∧
  ∀t. CLOSLANG_OP_v (ThunkOp t) = Conv (SOME (TypeStamp «Thunkop» 94 8)) [THUNK_OP_v t] -/
def CLOSLANG_OP_v : op → v
  | Label n => Conv (some (TypeStamp (implode (lit "Label")) 94 0)) [NUM_v n]
  | FFI m => Conv (some (TypeStamp (implode (lit "Ffi")) 94 1)) [STRING_v m]
  | IntOp i => Conv (some (TypeStamp (implode (lit "Intop")) 94 2)) [CLOSLANG_INT_OP_v i]
  | WordOp w => Conv (some (TypeStamp (implode (lit "Wordop")) 94 3)) [CLOSLANG_WORD_OP_v w]
  | BlockOp b => Conv (some (TypeStamp (implode (lit "Blockop")) 94 4)) [CLOSLANG_BLOCK_OP_v b]
  | GlobOp g => Conv (some (TypeStamp (implode (lit "Globop")) 94 5)) [CLOSLANG_GLOB_OP_v g]
  | MemOp m => Conv (some (TypeStamp (implode (lit "Memop")) 94 6)) [CLOSLANG_MEM_OP_v m]
  | Install => Conv (some (TypeStamp (implode (lit "Install")) 94 7)) []
  | ThunkOp t => Conv (some (TypeStamp (implode (lit "Thunkop")) 94 8)) [THUNK_OP_v t]

/- HOL4: (∀n. BVI_EXP_v (Var n) = Conv (SOME (TypeStamp «Var_2» 99 0)) [NUM_v n]) ∧
  (∀e1 e0 e. BVI_EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If_3» 99 1)) [BVI_EXP_v e; BVI_EXP_v e0; BVI_EXP_v e1]) ∧
  (∀l e. BVI_EXP_v (Let l e) = Conv (SOME (TypeStamp «Let_2» 99 2)) [BVI_EXP_v_aux_1 l; BVI_EXP_v e]) ∧
  (∀e. BVI_EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise_3» 99 3)) [BVI_EXP_v e]) ∧
  (∀e. BVI_EXP_v (Tick e) = Conv (SOME (TypeStamp «Tick_3» 99 4)) [BVI_EXP_v e]) ∧
  (∀o0 $o n l.
     BVI_EXP_v (Call n o0 l $o) =
     Conv (SOME (TypeStamp «Call_3» 99 5)) [NUM_v n; OPTION_v NUM_v o0; BVI_EXP_v_aux_1 l; BVI_EXP_v_aux_2 $o]) ∧
  (∀n0 n. BVI_EXP_v (Force n n0) = Conv (SOME (TypeStamp «Force_2» 99 6)) [NUM_v n; NUM_v n0]) ∧
  (∀ $o l. BVI_EXP_v (Op $o l) = Conv (SOME (TypeStamp «Op_1» 99 7)) [CLOSLANG_OP_v $o; BVI_EXP_v_aux_1 l]) ∧
  (∀n1 n0 n l e.
     BVI_EXP_v (LetCall n1 n0 n l e) =
     Conv (SOME (TypeStamp «Letcall» 99 8)) [NUM_v n1; NUM_v n0; NUM_v n; BVI_EXP_v_aux_1 l; BVI_EXP_v e]) ∧
  (∀l. BVI_EXP_v (Return l) = Conv (SOME (TypeStamp «Return_2» 99 9)) [BVI_EXP_v_aux_1 l]) ∧
  BVI_EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. BVI_EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [BVI_EXP_v h; BVI_EXP_v_aux_1 t]) ∧
  BVI_EXP_v_aux_2 NONE = Conv (SOME (TypeStamp «None» 2 0)) [] ∧
  ∀a. BVI_EXP_v_aux_2 (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [BVI_EXP_v a] -/
mutual
def BVI_EXP_v : bvi.exp → v
  | bvi.Var n => Conv (some (TypeStamp (implode (lit "Var_2")) 99 0)) [NUM_v n]
  | bvi.If e e0 e1 =>
    Conv (some (TypeStamp (implode (lit "If_3")) 99 1)) [BVI_EXP_v e, BVI_EXP_v e0, BVI_EXP_v e1]
  | bvi.Let l e => Conv (some (TypeStamp (implode (lit "Let_2")) 99 2)) [BVI_EXP_v_aux_1 l, BVI_EXP_v e]
  | bvi.Raise e => Conv (some (TypeStamp (implode (lit "Raise_3")) 99 3)) [BVI_EXP_v e]
  | bvi.Tick e => Conv (some (TypeStamp (implode (lit "Tick_3")) 99 4)) [BVI_EXP_v e]
  | bvi.Call n o0 l o =>
    Conv (some (TypeStamp (implode (lit "Call_3")) 99 5))
      [NUM_v n, OPTION_v NUM_v o0, BVI_EXP_v_aux_1 l, BVI_EXP_v_aux_2 o]
  | bvi.Force n n0 => Conv (some (TypeStamp (implode (lit "Force_2")) 99 6)) [NUM_v n, NUM_v n0]
  | bvi.Op o l => Conv (some (TypeStamp (implode (lit "Op_1")) 99 7)) [CLOSLANG_OP_v o, BVI_EXP_v_aux_1 l]
  | LetCall n1 n0 n l e =>
    Conv (some (TypeStamp (implode (lit "Letcall")) 99 8)) [NUM_v n1, NUM_v n0, NUM_v n, BVI_EXP_v_aux_1 l, BVI_EXP_v e]
  | Return l => Conv (some (TypeStamp (implode (lit "Return_2")) 99 9)) [BVI_EXP_v_aux_1 l]
def BVI_EXP_v_aux_1 : List bvi.exp → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t => Conv (some (TypeStamp (implode (lit "::")) 1 1)) [BVI_EXP_v h, BVI_EXP_v_aux_1 t]
def BVI_EXP_v_aux_2 : Option bvi.exp → v
  | none => Conv (some (TypeStamp (implode (lit "None")) 2 0)) []
  | some a => Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [BVI_EXP_v a]
end

/- HOL4: (∀n. BVL_EXP_v (Var n) = Conv (SOME (TypeStamp «Var_1» 98 0)) [NUM_v n]) ∧
  (∀e1 e0 e. BVL_EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If_2» 98 1)) [BVL_EXP_v e; BVL_EXP_v e0; BVL_EXP_v e1]) ∧
  (∀l e. BVL_EXP_v (Let l e) = Conv (SOME (TypeStamp «Let_1» 98 2)) [BVL_EXP_v_aux_1 l; BVL_EXP_v e]) ∧
  (∀e. BVL_EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise_2» 98 3)) [BVL_EXP_v e]) ∧
  (∀e0 e. BVL_EXP_v (Handle e e0) = Conv (SOME (TypeStamp «Handle_1» 98 4)) [BVL_EXP_v e; BVL_EXP_v e0]) ∧
  (∀e. BVL_EXP_v (Tick e) = Conv (SOME (TypeStamp «Tick_2» 98 5)) [BVL_EXP_v e]) ∧
  (∀ $o n l.
     BVL_EXP_v (Call n $o l) = Conv (SOME (TypeStamp «Call_2» 98 6)) [NUM_v n; OPTION_v NUM_v $o; BVL_EXP_v_aux_1 l]) ∧
  (∀n0 n. BVL_EXP_v (Force n n0) = Conv (SOME (TypeStamp «Force_1» 98 7)) [NUM_v n; NUM_v n0]) ∧
  (∀ $o l. BVL_EXP_v (Op $o l) = Conv (SOME (TypeStamp «Op» 98 8)) [CLOSLANG_OP_v $o; BVL_EXP_v_aux_1 l]) ∧
  BVL_EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. BVL_EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [BVL_EXP_v h; BVL_EXP_v_aux_1 t] -/
mutual
def BVL_EXP_v : bvl.exp → v
  | bvl.Var n => Conv (some (TypeStamp (implode (lit "Var_1")) 98 0)) [NUM_v n]
  | bvl.If e e0 e1 =>
    Conv (some (TypeStamp (implode (lit "If_2")) 98 1)) [BVL_EXP_v e, BVL_EXP_v e0, BVL_EXP_v e1]
  | bvl.Let l e => Conv (some (TypeStamp (implode (lit "Let_1")) 98 2)) [BVL_EXP_v_aux_1 l, BVL_EXP_v e]
  | bvl.Raise e => Conv (some (TypeStamp (implode (lit "Raise_2")) 98 3)) [BVL_EXP_v e]
  | bvl.Handle e e0 => Conv (some (TypeStamp (implode (lit "Handle_1")) 98 4)) [BVL_EXP_v e, BVL_EXP_v e0]
  | bvl.Tick e => Conv (some (TypeStamp (implode (lit "Tick_2")) 98 5)) [BVL_EXP_v e]
  | bvl.Call n o l =>
    Conv (some (TypeStamp (implode (lit "Call_2")) 98 6)) [NUM_v n, OPTION_v NUM_v o, BVL_EXP_v_aux_1 l]
  | bvl.Force n n0 => Conv (some (TypeStamp (implode (lit "Force_1")) 98 7)) [NUM_v n, NUM_v n0]
  | bvl.Op o l => Conv (some (TypeStamp (implode (lit "Op")) 98 8)) [CLOSLANG_OP_v o, BVL_EXP_v_aux_1 l]
def BVL_EXP_v_aux_1 : List bvl.exp → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t => Conv (some (TypeStamp (implode (lit "::")) 1 1)) [BVL_EXP_v h, BVL_EXP_v_aux_1 t]
end

/- HOL4: (∀n n0 n1 n2.
     BACKEND_COMMON_TRA_v (SourceLoc n n0 n1 n2) =
     Conv (SOME (TypeStamp «Sourceloc» 76 0)) [NUM_v n; NUM_v n0; NUM_v n1; NUM_v n2]) ∧
  (∀t n. BACKEND_COMMON_TRA_v (t ▷ n) = Conv (SOME (TypeStamp «Cons» 76 1)) [BACKEND_COMMON_TRA_v t; NUM_v n]) ∧
  (∀t t0.
     BACKEND_COMMON_TRA_v (Union t t0) =
     Conv (SOME (TypeStamp «Union» 76 2)) [BACKEND_COMMON_TRA_v t; BACKEND_COMMON_TRA_v t0]) ∧
  BACKEND_COMMON_TRA_v None = Conv (SOME (TypeStamp «None_1» 76 3)) [] -/
def BACKEND_COMMON_TRA_v : tra → v
  | SourceLoc n n0 n1 n2 =>
    Conv (some (TypeStamp (implode (lit "Sourceloc")) 76 0)) [NUM_v n, NUM_v n0, NUM_v n1, NUM_v n2]
  | backend_common.Cons t n =>
    Conv (some (TypeStamp (implode (lit "Cons")) 76 1)) [BACKEND_COMMON_TRA_v t, NUM_v n]
  | backend_common.Union t t0 =>
    Conv (some (TypeStamp (implode (lit "Union")) 76 2)) [BACKEND_COMMON_TRA_v t, BACKEND_COMMON_TRA_v t0]
  | None => Conv (some (TypeStamp (implode (lit "None_1")) 76 3)) []

/- HOL4: (∀t n. CLOSLANG_EXP_v (Var t n) = Conv (SOME (TypeStamp «Var_3» 100 0)) [BACKEND_COMMON_TRA_v t; NUM_v n]) ∧
  (∀t e1 e0 e.
     CLOSLANG_EXP_v (If t e e0 e1) =
     Conv (SOME (TypeStamp «If_4» 100 1))
       [BACKEND_COMMON_TRA_v t; CLOSLANG_EXP_v e; CLOSLANG_EXP_v e0; CLOSLANG_EXP_v e1]) ∧
  (∀t l e.
     CLOSLANG_EXP_v (Let t l e) =
     Conv (SOME (TypeStamp «Let_3» 100 2)) [BACKEND_COMMON_TRA_v t; CLOSLANG_EXP_v_aux_1 l; CLOSLANG_EXP_v e]) ∧
  (∀t e. CLOSLANG_EXP_v (Raise t e) = Conv (SOME (TypeStamp «Raise_4» 100 3)) [BACKEND_COMMON_TRA_v t; CLOSLANG_EXP_v e]) ∧
  (∀t e0 e.
     CLOSLANG_EXP_v (Handle t e e0) =
     Conv (SOME (TypeStamp «Handle_2» 100 4)) [BACKEND_COMMON_TRA_v t; CLOSLANG_EXP_v e; CLOSLANG_EXP_v e0]) ∧
  (∀t e. CLOSLANG_EXP_v (Tick t e) = Conv (SOME (TypeStamp «Tick_4» 100 5)) [BACKEND_COMMON_TRA_v t; CLOSLANG_EXP_v e]) ∧
  (∀t n0 n l.
     CLOSLANG_EXP_v (Call t n0 n l) =
     Conv (SOME (TypeStamp «Call_4» 100 6)) [BACKEND_COMMON_TRA_v t; NUM_v n0; NUM_v n; CLOSLANG_EXP_v_aux_1 l]) ∧
  (∀t $o l e.
     CLOSLANG_EXP_v (App t $o e l) =
     Conv (SOME (TypeStamp «App_1» 100 7))
       [BACKEND_COMMON_TRA_v t; OPTION_v NUM_v $o; CLOSLANG_EXP_v e; CLOSLANG_EXP_v_aux_1 l]) ∧
  (∀o0 $o n m e.
     CLOSLANG_EXP_v (Fn m o0 $o n e) =
     Conv (SOME (TypeStamp «Fn» 100 8))
       [STRING_v m; OPTION_v NUM_v o0; OPTION_v (LIST_v NUM_v) $o; NUM_v n; CLOSLANG_EXP_v e]) ∧
  (∀o0 $o l0 l e.
     CLOSLANG_EXP_v (Letrec l0 o0 $o l e) =
     Conv (SOME (TypeStamp «Letrec_1» 100 9))
       [LIST_v STRING_v l0; OPTION_v NUM_v o0; OPTION_v (LIST_v NUM_v) $o; CLOSLANG_EXP_v_aux_2 l; CLOSLANG_EXP_v e]) ∧
  (∀t $o l.
     CLOSLANG_EXP_v (Op t $o l) =
     Conv (SOME (TypeStamp «Op_2» 100 10)) [BACKEND_COMMON_TRA_v t; CLOSLANG_OP_v $o; CLOSLANG_EXP_v_aux_1 l]) ∧
  CLOSLANG_EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. CLOSLANG_EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [CLOSLANG_EXP_v h; CLOSLANG_EXP_v_aux_1 t]) ∧
  CLOSLANG_EXP_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. CLOSLANG_EXP_v_aux_2 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [CLOSLANG_EXP_v_aux_3 h; CLOSLANG_EXP_v_aux_2 t]) ∧
  ∀p_2 p_1. CLOSLANG_EXP_v_aux_3 (p_1,p_2) = Conv NONE [NUM_v p_1; CLOSLANG_EXP_v p_2] -/
mutual
def CLOSLANG_EXP_v : closLang.exp → v
  | closLang.Var t n =>
    Conv (some (TypeStamp (implode (lit "Var_3")) 100 0)) [BACKEND_COMMON_TRA_v t, NUM_v n]
  | closLang.If t e e0 e1 =>
    Conv (some (TypeStamp (implode (lit "If_4")) 100 1))
      [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e, CLOSLANG_EXP_v e0, CLOSLANG_EXP_v e1]
  | closLang.Let t l e =>
    Conv (some (TypeStamp (implode (lit "Let_3")) 100 2))
      [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v_aux_1 l, CLOSLANG_EXP_v e]
  | closLang.Raise t e =>
    Conv (some (TypeStamp (implode (lit "Raise_4")) 100 3)) [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e]
  | closLang.Handle t e e0 =>
    Conv (some (TypeStamp (implode (lit "Handle_2")) 100 4)) [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e, CLOSLANG_EXP_v e0]
  | closLang.Tick t e =>
    Conv (some (TypeStamp (implode (lit "Tick_4")) 100 5)) [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e]
  | closLang.Call t n0 n l =>
    Conv (some (TypeStamp (implode (lit "Call_4")) 100 6))
      [BACKEND_COMMON_TRA_v t, NUM_v n0, NUM_v n, CLOSLANG_EXP_v_aux_1 l]
  | App t o e l =>
    Conv (some (TypeStamp (implode (lit "App_1")) 100 7))
      [BACKEND_COMMON_TRA_v t, OPTION_v NUM_v o, CLOSLANG_EXP_v e, CLOSLANG_EXP_v_aux_1 l]
  | Fn m o0 o n e =>
    Conv (some (TypeStamp (implode (lit "Fn")) 100 8))
      [STRING_v m, OPTION_v NUM_v o0, OPTION_v (LIST_v NUM_v) o, NUM_v n, CLOSLANG_EXP_v e]
  | Letrec l0 o0 o l e =>
    Conv (some (TypeStamp (implode (lit "Letrec_1")) 100 9))
      [LIST_v STRING_v l0, OPTION_v NUM_v o0, OPTION_v (LIST_v NUM_v) o, CLOSLANG_EXP_v_aux_2 l, CLOSLANG_EXP_v e]
  | closLang.Op t o l =>
    Conv (some (TypeStamp (implode (lit "Op_2")) 100 10))
      [BACKEND_COMMON_TRA_v t, CLOSLANG_OP_v o, CLOSLANG_EXP_v_aux_1 l]
def CLOSLANG_EXP_v_aux_1 : List closLang.exp → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t => Conv (some (TypeStamp (implode (lit "::")) 1 1)) [CLOSLANG_EXP_v h, CLOSLANG_EXP_v_aux_1 t]
def CLOSLANG_EXP_v_aux_2 : List (Nat × closLang.exp) → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t =>
    Conv (some (TypeStamp (implode (lit "::")) 1 1)) [CLOSLANG_EXP_v_aux_3 h, CLOSLANG_EXP_v_aux_2 t]
def CLOSLANG_EXP_v_aux_3 : Nat × closLang.exp → v
  | (p_1, p_2) => Conv none [NUM_v p_1, CLOSLANG_EXP_v p_2]
end

end explorerProg

namespace explorerProg
open HOL
open jsonLang (Object obj)
open mlstring (mlstring)

/- HOL4: json_to_mlstring_ind ⇔
  ∀P0 P1.
    (∀v8.
       (∀x4_v2_ x3_v4_.
          (v8 = Object x4_v2_ ⇒ ∀x1_v1_. MEM x1_v1_ x4_v2_ ⇒ P1 x1_v1_) ∧
          (v8 = Array x3_v4_ ⇒ ∀x2_v3_. MEM x2_v3_ x3_v4_ ⇒ P0 x2_v3_)) ⇒
       P0 v8) ∧ (∀v4. (∀x2_v2_ x1_v1_. v4 = (x2_v2_,x1_v1_) ⇒ P0 x1_v1_) ⇒ P1 v4) ⇒
    (∀v8. P0 v8) ∧ ∀v4. P1 v4 -/
def json_to_mlstring_ind : Prop :=
  ∀ (P0 : obj → Prop) (P1 : mlstring × obj → Prop),
    ((∀ (v8 : obj),
          (∀ (x4_v2_ : List (mlstring × obj)) (x3_v4_ : List obj),
              (v8 = Object x4_v2_ → ∀ (x1_v1_ : mlstring × obj), MEM x1_v1_ x4_v2_ → P1 x1_v1_) ∧
                (v8 = jsonLang.Array x3_v4_ → ∀ (x2_v3_ : obj), MEM x2_v3_ x3_v4_ → P0 x2_v3_)) →
            P0 v8) ∧
        ∀ (v4 : mlstring × obj), (∀ (x2_v2_ : mlstring) (x1_v1_ : obj), v4 = (x2_v2_, x1_v1_) → P0 x1_v1_) → P1 v4) →
      (∀ (v8 : obj), P0 v8) ∧ ∀ (v4 : mlstring × obj), P1 v4

/- HOL4: ∀a0.
    num_to_varn_aux_side a0 ⇔
    (a0 < 26 ⇒ 97 + a0 < 256) ∧ (¬(a0 < 26) ⇒ ((T ∧ 97 + a0 MOD 26 < 256) ∧ T) ∧ num_to_varn_aux_side (a0 DIV 26 − 1)) -/
def num_to_varn_aux_side (a0 : Nat) : Prop :=
  (a0 < 26 → 97 + a0 < 256) ∧ (¬a0 < 26 → ((True ∧ 97 + a0 % 26 < 256) ∧ True) ∧ num_to_varn_aux_side (a0 / 26 - 1))

end explorerProg

namespace explorerProg
open HOL
open displayLang (sExp)
open mlstring (mlstring)
open presLang (string_imp)

/- HOL4: json_to_mlstring_ind -/
theorem json_to_mlstring_ind_thm : json_to_mlstring_ind := by
  intro P Q h
  have allP (v : jsonLang.obj) : P v := by
    refine (_root_.measure (sizeOf : jsonLang.obj → Nat)).wf.induction v ?_
    · intro v ih
      apply h.1
      intro xs ys
      constructor
      · rintro rfl p hp
        apply h.2
        rintro x y rfl
        apply ih y
        have hl := List.sizeOf_lt_of_mem hp
        change 1 + sizeOf x + sizeOf y < sizeOf xs at hl
        simp_wf
        omega
      · rintro rfl y hy
        apply ih y
        have hl := List.sizeOf_lt_of_mem hy
        simp_wf
        omega
  refine ⟨allP, fun p => h.2 p ?_⟩
  exact fun _ y _ => allP y

/- HOL4: ∀n. num_to_varn_aux_side n -/
theorem num_to_varn_aux_side_thm (n : Nat) : num_to_varn_aux_side n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [num_to_varn_aux_side]
    exact ⟨by omega, fun h => ⟨⟨⟨trivial, by omega⟩, trivial⟩, ih _ (by omega)⟩⟩

/- HOL4: string_imp = (λs. String s) -/
theorem string_imp_thm : string_imp = fun s => displayLang.String s := by
  rfl

end explorerProg
