import CakeML.Basis.AstProg
import CakeML.Aux.M16PartY.Concat
import CakeML.Compiler.Encoders.Ag32.Ag32Target

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32Prog
open HOL
open AstProg (SHIFT_TYPE)
open asm (ARMv7 ARMv8 AddCarry AddOverflow Addr Ag32 Arith Binop Call Const FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Inst Jump JumpCmp JumpReg Load Load16 Load32 Load8 Loc LongDiv LongMul Lower MIPS Mem NotEqual NotLess NotLower NotTest RISC_V Reg Shift Skip Store Store16 Store32 Store8 SubOverflow Test Xor addr architecture arith asm asm_config binop cmp fp inst memop reg_imm x86_64)
open ast (shift)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE WORD)
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp stamp v)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (∀v. ASM_ARCHITECTURE_TYPE ARMv7 v ⇔ v = Conv (SOME (TypeStamp «Armv7» 68 0)) []) ∧
  (∀v. ASM_ARCHITECTURE_TYPE ARMv8 v ⇔ v = Conv (SOME (TypeStamp «Armv8» 68 1)) []) ∧
  (∀v. ASM_ARCHITECTURE_TYPE MIPS v ⇔ v = Conv (SOME (TypeStamp «Mips» 68 2)) []) ∧
  (∀v. ASM_ARCHITECTURE_TYPE RISC_V v ⇔ v = Conv (SOME (TypeStamp «Risc_v» 68 3)) []) ∧
  (∀v. ASM_ARCHITECTURE_TYPE Ag32 v ⇔ v = Conv (SOME (TypeStamp «Ag32» 68 4)) []) ∧
  ∀v. ASM_ARCHITECTURE_TYPE x86_64 v ⇔ v = Conv (SOME (TypeStamp «X86_64» 68 5)) [] -/
def ASM_ARCHITECTURE_TYPE : architecture → semanticPrimitives.v → Prop
  | ARMv7, v => v = Conv (some (TypeStamp (implode (lit "Armv7")) 68 0)) []
  | ARMv8, v => v = Conv (some (TypeStamp (implode (lit "Armv8")) 68 1)) []
  | MIPS, v => v = Conv (some (TypeStamp (implode (lit "Mips")) 68 2)) []
  | RISC_V, v => v = Conv (some (TypeStamp (implode (lit "Risc_v")) 68 3)) []
  | Ag32, v => v = Conv (some (TypeStamp (implode (lit "Ag32")) 68 4)) []
  | x86_64, v => v = Conv (some (TypeStamp (implode (lit "X86_64")) 68 5)) []

/- HOL4: (∀v. ASM_CMP_TYPE Equal v ⇔ v = Conv (SOME (TypeStamp «Equal_1» 60 0)) []) ∧
  (∀v. ASM_CMP_TYPE Lower v ⇔ v = Conv (SOME (TypeStamp «Lower» 60 1)) []) ∧
  (∀v. ASM_CMP_TYPE Less v ⇔ v = Conv (SOME (TypeStamp «Less_1» 60 2)) []) ∧
  (∀v. ASM_CMP_TYPE Test v ⇔ v = Conv (SOME (TypeStamp «Test» 60 3)) []) ∧
  (∀v. ASM_CMP_TYPE NotEqual v ⇔ v = Conv (SOME (TypeStamp «Notequal» 60 4)) []) ∧
  (∀v. ASM_CMP_TYPE NotLower v ⇔ v = Conv (SOME (TypeStamp «Notlower» 60 5)) []) ∧
  (∀v. ASM_CMP_TYPE NotLess v ⇔ v = Conv (SOME (TypeStamp «Notless» 60 6)) []) ∧
  ∀v. ASM_CMP_TYPE NotTest v ⇔ v = Conv (SOME (TypeStamp «Nottest» 60 7)) [] -/
def ASM_CMP_TYPE : cmp → semanticPrimitives.v → Prop
  | asm.Equal, v => v = Conv (some (TypeStamp (implode (lit "Equal_1")) 60 0)) []
  | Lower, v => v = Conv (some (TypeStamp (implode (lit "Lower")) 60 1)) []
  | asm.Less, v => v = Conv (some (TypeStamp (implode (lit "Less_1")) 60 2)) []
  | Test, v => v = Conv (some (TypeStamp (implode (lit "Test")) 60 3)) []
  | NotEqual, v => v = Conv (some (TypeStamp (implode (lit "Notequal")) 60 4)) []
  | NotLower, v => v = Conv (some (TypeStamp (implode (lit "Notlower")) 60 5)) []
  | NotLess, v => v = Conv (some (TypeStamp (implode (lit "Notless")) 60 6)) []
  | NotTest, v => v = Conv (some (TypeStamp (implode (lit "Nottest")) 60 7)) []

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    ASM_ADDR_TYPE (Addr x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Addr» 64 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧ INT x_1_x1_2_ v1_2 -/
def ASM_ADDR_TYPE : addr → semanticPrimitives.v → Prop
  | Addr x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Addr")) 64 0)) [v1_1, v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧ INT x_1_x1_2_ v1_2

/- HOL4: (∀v. ASM_BINOP_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add» 59 0)) []) ∧
  (∀v. ASM_BINOP_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub» 59 1)) []) ∧
  (∀v. ASM_BINOP_TYPE And v ⇔ v = Conv (SOME (TypeStamp «And» 59 2)) []) ∧
  (∀v. ASM_BINOP_TYPE Or v ⇔ v = Conv (SOME (TypeStamp «Or» 59 3)) []) ∧
  ∀v. ASM_BINOP_TYPE Xor v ⇔ v = Conv (SOME (TypeStamp «Xor» 59 4)) [] -/
def ASM_BINOP_TYPE : binop → semanticPrimitives.v → Prop
  | asm.Add, v => v = Conv (some (TypeStamp (implode (lit "Add")) 59 0)) []
  | asm.Sub, v => v = Conv (some (TypeStamp (implode (lit "Sub")) 59 1)) []
  | asm.And, v => v = Conv (some (TypeStamp (implode (lit "And")) 59 2)) []
  | asm.Or, v => v = Conv (some (TypeStamp (implode (lit "Or")) 59 3)) []
  | Xor, v => v = Conv (some (TypeStamp (implode (lit "Xor")) 59 4)) []

/- HOL4: (∀x_1_x1_1_ v.
     ASM_REG_IMM_TYPE (Reg x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Reg_1» 61 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    ASM_REG_IMM_TYPE (Imm x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Imm_1» 61 1)) [v1_1] ∧ INT x_2_x2_1_ v1_1 -/
def ASM_REG_IMM_TYPE : reg_imm → semanticPrimitives.v → Prop
  | Reg x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Reg_1")) 61 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1
  | Imm x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Imm_1")) 61 1)) [v1_1] ∧ INT x_2_x2_1_ v1_1

/- HOL4: (∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
     ASM_ARITH_TYPE (Binop x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
     ∃v10_1 v10_2 v10_3 v10_4.
       v = Conv (SOME (TypeStamp «Binop» 62 0)) [v10_1; v10_2; v10_3; v10_4] ∧ ASM_BINOP_TYPE x_4_x1_1_ v10_1 ∧
       NUM x_3_x1_2_ v10_2 ∧ NUM x_2_x1_3_ v10_3 ∧ ASM_REG_IMM_TYPE x_1_x1_4_ v10_4) ∧
  (∀x_8_x2_1_ x_7_x2_2_ x_6_x2_3_ x_5_x2_4_ v.
     ASM_ARITH_TYPE (Shift x_8_x2_1_ x_7_x2_2_ x_6_x2_3_ x_5_x2_4_) v ⇔
     ∃v9_1 v9_2 v9_3 v9_4.
       v = Conv (SOME (TypeStamp «Shift_1» 62 1)) [v9_1; v9_2; v9_3; v9_4] ∧ SHIFT_TYPE x_8_x2_1_ v9_1 ∧
       NUM x_7_x2_2_ v9_2 ∧ NUM x_6_x2_3_ v9_3 ∧ ASM_REG_IMM_TYPE x_5_x2_4_ v9_4) ∧
  (∀x_11_x3_1_ x_10_x3_2_ x_9_x3_3_ v.
     ASM_ARITH_TYPE (Div x_11_x3_1_ x_10_x3_2_ x_9_x3_3_) v ⇔
     ∃v8_1 v8_2 v8_3.
       v = Conv (SOME (TypeStamp «Div_1» 62 2)) [v8_1; v8_2; v8_3] ∧ NUM x_11_x3_1_ v8_1 ∧ NUM x_10_x3_2_ v8_2 ∧
       NUM x_9_x3_3_ v8_3) ∧
  (∀x_15_x4_1_ x_14_x4_2_ x_13_x4_3_ x_12_x4_4_ v.
     ASM_ARITH_TYPE (LongMul x_15_x4_1_ x_14_x4_2_ x_13_x4_3_ x_12_x4_4_) v ⇔
     ∃v7_1 v7_2 v7_3 v7_4.
       v = Conv (SOME (TypeStamp «Longmul» 62 3)) [v7_1; v7_2; v7_3; v7_4] ∧ NUM x_15_x4_1_ v7_1 ∧ NUM x_14_x4_2_ v7_2 ∧
       NUM x_13_x4_3_ v7_3 ∧ NUM x_12_x4_4_ v7_4) ∧
  (∀x_20_x5_1_ x_19_x5_2_ x_18_x5_3_ x_17_x5_4_ x_16_x5_5_ v.
     ASM_ARITH_TYPE (LongDiv x_20_x5_1_ x_19_x5_2_ x_18_x5_3_ x_17_x5_4_ x_16_x5_5_) v ⇔
     ∃v6_1 v6_2 v6_3 v6_4 v6_5.
       v = Conv (SOME (TypeStamp «Longdiv» 62 4)) [v6_1; v6_2; v6_3; v6_4; v6_5] ∧ NUM x_20_x5_1_ v6_1 ∧
       NUM x_19_x5_2_ v6_2 ∧ NUM x_18_x5_3_ v6_3 ∧ NUM x_17_x5_4_ v6_4 ∧ NUM x_16_x5_5_ v6_5) ∧
  (∀x_24_x6_1_ x_23_x6_2_ x_22_x6_3_ x_21_x6_4_ v.
     ASM_ARITH_TYPE (AddCarry x_24_x6_1_ x_23_x6_2_ x_22_x6_3_ x_21_x6_4_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4.
       v = Conv (SOME (TypeStamp «Addcarry» 62 5)) [v5_1; v5_2; v5_3; v5_4] ∧ NUM x_24_x6_1_ v5_1 ∧
       NUM x_23_x6_2_ v5_2 ∧ NUM x_22_x6_3_ v5_3 ∧ NUM x_21_x6_4_ v5_4) ∧
  (∀x_28_x7_1_ x_27_x7_2_ x_26_x7_3_ x_25_x7_4_ v.
     ASM_ARITH_TYPE (AddOverflow x_28_x7_1_ x_27_x7_2_ x_26_x7_3_ x_25_x7_4_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4.
       v = Conv (SOME (TypeStamp «Addoverflow» 62 6)) [v4_1; v4_2; v4_3; v4_4] ∧ NUM x_28_x7_1_ v4_1 ∧
       NUM x_27_x7_2_ v4_2 ∧ NUM x_26_x7_3_ v4_3 ∧ NUM x_25_x7_4_ v4_4) ∧
  (∀x_32_x8_1_ x_31_x8_2_ x_30_x8_3_ x_29_x8_4_ v.
     ASM_ARITH_TYPE (SubOverflow x_32_x8_1_ x_31_x8_2_ x_30_x8_3_ x_29_x8_4_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4.
       v = Conv (SOME (TypeStamp «Suboverflow» 62 7)) [v3_1; v3_2; v3_3; v3_4] ∧ NUM x_32_x8_1_ v3_1 ∧
       NUM x_31_x8_2_ v3_2 ∧ NUM x_30_x8_3_ v3_3 ∧ NUM x_29_x8_4_ v3_4) ∧
  (∀x_36_x9_1_ x_35_x9_2_ x_34_x9_3_ x_33_x9_4_ v.
     ASM_ARITH_TYPE (IMul x_36_x9_1_ x_35_x9_2_ x_34_x9_3_ x_33_x9_4_) v ⇔
     ∃v2_1 v2_2 v2_3 v2_4.
       v = Conv (SOME (TypeStamp «Imul» 62 8)) [v2_1; v2_2; v2_3; v2_4] ∧ NUM x_36_x9_1_ v2_1 ∧ NUM x_35_x9_2_ v2_2 ∧
       NUM x_34_x9_3_ v2_3 ∧ NUM x_33_x9_4_ v2_4) ∧
  ∀x_40_x10_1_ x_39_x10_2_ x_38_x10_3_ x_37_x10_4_ v.
    ASM_ARITH_TYPE (IDiv x_40_x10_1_ x_39_x10_2_ x_38_x10_3_ x_37_x10_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Idiv» 62 9)) [v1_1; v1_2; v1_3; v1_4] ∧ NUM x_40_x10_1_ v1_1 ∧ NUM x_39_x10_2_ v1_2 ∧
      NUM x_38_x10_3_ v1_3 ∧ NUM x_37_x10_4_ v1_4 -/
def ASM_ARITH_TYPE : arith → semanticPrimitives.v → Prop
  | Binop x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v =>
    ∃ v10_1 v10_2 v10_3 v10_4,
      v = Conv (some (TypeStamp (implode (lit "Binop")) 62 0)) [v10_1, v10_2, v10_3, v10_4] ∧
        ASM_BINOP_TYPE x_4_x1_1_ v10_1 ∧ NUM x_3_x1_2_ v10_2 ∧ NUM x_2_x1_3_ v10_3 ∧ ASM_REG_IMM_TYPE x_1_x1_4_ v10_4
  | Shift x_8_x2_1_ x_7_x2_2_ x_6_x2_3_ x_5_x2_4_, v =>
    ∃ v9_1 v9_2 v9_3 v9_4,
      v = Conv (some (TypeStamp (implode (lit "Shift_1")) 62 1)) [v9_1, v9_2, v9_3, v9_4] ∧
        SHIFT_TYPE x_8_x2_1_ v9_1 ∧ NUM x_7_x2_2_ v9_2 ∧ NUM x_6_x2_3_ v9_3 ∧ ASM_REG_IMM_TYPE x_5_x2_4_ v9_4
  | asm.Div x_11_x3_1_ x_10_x3_2_ x_9_x3_3_, v =>
    ∃ v8_1 v8_2 v8_3,
      v = Conv (some (TypeStamp (implode (lit "Div_1")) 62 2)) [v8_1, v8_2, v8_3] ∧
        NUM x_11_x3_1_ v8_1 ∧ NUM x_10_x3_2_ v8_2 ∧ NUM x_9_x3_3_ v8_3
  | LongMul x_15_x4_1_ x_14_x4_2_ x_13_x4_3_ x_12_x4_4_, v =>
    ∃ v7_1 v7_2 v7_3 v7_4,
      v = Conv (some (TypeStamp (implode (lit "Longmul")) 62 3)) [v7_1, v7_2, v7_3, v7_4] ∧
        NUM x_15_x4_1_ v7_1 ∧ NUM x_14_x4_2_ v7_2 ∧ NUM x_13_x4_3_ v7_3 ∧ NUM x_12_x4_4_ v7_4
  | LongDiv x_20_x5_1_ x_19_x5_2_ x_18_x5_3_ x_17_x5_4_ x_16_x5_5_, v =>
    ∃ v6_1 v6_2 v6_3 v6_4 v6_5,
      v = Conv (some (TypeStamp (implode (lit "Longdiv")) 62 4)) [v6_1, v6_2, v6_3, v6_4, v6_5] ∧
        NUM x_20_x5_1_ v6_1 ∧ NUM x_19_x5_2_ v6_2 ∧ NUM x_18_x5_3_ v6_3 ∧ NUM x_17_x5_4_ v6_4 ∧ NUM x_16_x5_5_ v6_5
  | AddCarry x_24_x6_1_ x_23_x6_2_ x_22_x6_3_ x_21_x6_4_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4,
      v = Conv (some (TypeStamp (implode (lit "Addcarry")) 62 5)) [v5_1, v5_2, v5_3, v5_4] ∧
        NUM x_24_x6_1_ v5_1 ∧ NUM x_23_x6_2_ v5_2 ∧ NUM x_22_x6_3_ v5_3 ∧ NUM x_21_x6_4_ v5_4
  | AddOverflow x_28_x7_1_ x_27_x7_2_ x_26_x7_3_ x_25_x7_4_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4,
      v = Conv (some (TypeStamp (implode (lit "Addoverflow")) 62 6)) [v4_1, v4_2, v4_3, v4_4] ∧
        NUM x_28_x7_1_ v4_1 ∧ NUM x_27_x7_2_ v4_2 ∧ NUM x_26_x7_3_ v4_3 ∧ NUM x_25_x7_4_ v4_4
  | SubOverflow x_32_x8_1_ x_31_x8_2_ x_30_x8_3_ x_29_x8_4_, v =>
    ∃ v3_1 v3_2 v3_3 v3_4,
      v = Conv (some (TypeStamp (implode (lit "Suboverflow")) 62 7)) [v3_1, v3_2, v3_3, v3_4] ∧
        NUM x_32_x8_1_ v3_1 ∧ NUM x_31_x8_2_ v3_2 ∧ NUM x_30_x8_3_ v3_3 ∧ NUM x_29_x8_4_ v3_4
  | IMul x_36_x9_1_ x_35_x9_2_ x_34_x9_3_ x_33_x9_4_, v =>
    ∃ v2_1 v2_2 v2_3 v2_4,
      v = Conv (some (TypeStamp (implode (lit "Imul")) 62 8)) [v2_1, v2_2, v2_3, v2_4] ∧
        NUM x_36_x9_1_ v2_1 ∧ NUM x_35_x9_2_ v2_2 ∧ NUM x_34_x9_3_ v2_3 ∧ NUM x_33_x9_4_ v2_4
  | IDiv x_40_x10_1_ x_39_x10_2_ x_38_x10_3_ x_37_x10_4_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Idiv")) 62 9)) [v1_1, v1_2, v1_3, v1_4] ∧
        NUM x_40_x10_1_ v1_1 ∧ NUM x_39_x10_2_ v1_2 ∧ NUM x_38_x10_3_ v1_3 ∧ NUM x_37_x10_4_ v1_4

/- HOL4: (∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     ASM_FP_TYPE (FPLess x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v16_1 v16_2 v16_3.
       v = Conv (SOME (TypeStamp «Fpless» 65 0)) [v16_1; v16_2; v16_3] ∧ NUM x_3_x1_1_ v16_1 ∧ NUM x_2_x1_2_ v16_2 ∧
       NUM x_1_x1_3_ v16_3) ∧
  (∀x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ v.
     ASM_FP_TYPE (FPLessEqual x_6_x2_1_ x_5_x2_2_ x_4_x2_3_) v ⇔
     ∃v15_1 v15_2 v15_3.
       v = Conv (SOME (TypeStamp «Fplessequal» 65 1)) [v15_1; v15_2; v15_3] ∧ NUM x_6_x2_1_ v15_1 ∧
       NUM x_5_x2_2_ v15_2 ∧ NUM x_4_x2_3_ v15_3) ∧
  (∀x_9_x3_1_ x_8_x3_2_ x_7_x3_3_ v.
     ASM_FP_TYPE (FPEqual x_9_x3_1_ x_8_x3_2_ x_7_x3_3_) v ⇔
     ∃v14_1 v14_2 v14_3.
       v = Conv (SOME (TypeStamp «Fpequal» 65 2)) [v14_1; v14_2; v14_3] ∧ NUM x_9_x3_1_ v14_1 ∧ NUM x_8_x3_2_ v14_2 ∧
       NUM x_7_x3_3_ v14_3) ∧
  (∀x_11_x4_1_ x_10_x4_2_ v.
     ASM_FP_TYPE (FPAbs x_11_x4_1_ x_10_x4_2_) v ⇔
     ∃v13_1 v13_2. v = Conv (SOME (TypeStamp «Fpabs» 65 3)) [v13_1; v13_2] ∧ NUM x_11_x4_1_ v13_1 ∧ NUM x_10_x4_2_ v13_2) ∧
  (∀x_13_x5_1_ x_12_x5_2_ v.
     ASM_FP_TYPE (FPNeg x_13_x5_1_ x_12_x5_2_) v ⇔
     ∃v12_1 v12_2. v = Conv (SOME (TypeStamp «Fpneg» 65 4)) [v12_1; v12_2] ∧ NUM x_13_x5_1_ v12_1 ∧ NUM x_12_x5_2_ v12_2) ∧
  (∀x_15_x6_1_ x_14_x6_2_ v.
     ASM_FP_TYPE (FPSqrt x_15_x6_1_ x_14_x6_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Fpsqrt» 65 5)) [v11_1; v11_2] ∧ NUM x_15_x6_1_ v11_1 ∧ NUM x_14_x6_2_ v11_2) ∧
  (∀x_18_x7_1_ x_17_x7_2_ x_16_x7_3_ v.
     ASM_FP_TYPE (FPAdd x_18_x7_1_ x_17_x7_2_ x_16_x7_3_) v ⇔
     ∃v10_1 v10_2 v10_3.
       v = Conv (SOME (TypeStamp «Fpadd» 65 6)) [v10_1; v10_2; v10_3] ∧ NUM x_18_x7_1_ v10_1 ∧ NUM x_17_x7_2_ v10_2 ∧
       NUM x_16_x7_3_ v10_3) ∧
  (∀x_21_x8_1_ x_20_x8_2_ x_19_x8_3_ v.
     ASM_FP_TYPE (FPSub x_21_x8_1_ x_20_x8_2_ x_19_x8_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Fpsub» 65 7)) [v9_1; v9_2; v9_3] ∧ NUM x_21_x8_1_ v9_1 ∧ NUM x_20_x8_2_ v9_2 ∧
       NUM x_19_x8_3_ v9_3) ∧
  (∀x_24_x9_1_ x_23_x9_2_ x_22_x9_3_ v.
     ASM_FP_TYPE (FPMul x_24_x9_1_ x_23_x9_2_ x_22_x9_3_) v ⇔
     ∃v8_1 v8_2 v8_3.
       v = Conv (SOME (TypeStamp «Fpmul» 65 8)) [v8_1; v8_2; v8_3] ∧ NUM x_24_x9_1_ v8_1 ∧ NUM x_23_x9_2_ v8_2 ∧
       NUM x_22_x9_3_ v8_3) ∧
  (∀x_27_x10_1_ x_26_x10_2_ x_25_x10_3_ v.
     ASM_FP_TYPE (FPDiv x_27_x10_1_ x_26_x10_2_ x_25_x10_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «Fpdiv» 65 9)) [v7_1; v7_2; v7_3] ∧ NUM x_27_x10_1_ v7_1 ∧ NUM x_26_x10_2_ v7_2 ∧
       NUM x_25_x10_3_ v7_3) ∧
  (∀x_30_x11_1_ x_29_x11_2_ x_28_x11_3_ v.
     ASM_FP_TYPE (FPFma x_30_x11_1_ x_29_x11_2_ x_28_x11_3_) v ⇔
     ∃v6_1 v6_2 v6_3.
       v = Conv (SOME (TypeStamp «Fpfma» 65 10)) [v6_1; v6_2; v6_3] ∧ NUM x_30_x11_1_ v6_1 ∧ NUM x_29_x11_2_ v6_2 ∧
       NUM x_28_x11_3_ v6_3) ∧
  (∀x_32_x12_1_ x_31_x12_2_ v.
     ASM_FP_TYPE (FPMov x_32_x12_1_ x_31_x12_2_) v ⇔
     ∃v5_1 v5_2. v = Conv (SOME (TypeStamp «Fpmov» 65 11)) [v5_1; v5_2] ∧ NUM x_32_x12_1_ v5_1 ∧ NUM x_31_x12_2_ v5_2) ∧
  (∀x_35_x13_1_ x_34_x13_2_ x_33_x13_3_ v.
     ASM_FP_TYPE (FPMovToReg x_35_x13_1_ x_34_x13_2_ x_33_x13_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «Fpmovtoreg» 65 12)) [v4_1; v4_2; v4_3] ∧ NUM x_35_x13_1_ v4_1 ∧ NUM x_34_x13_2_ v4_2 ∧
       NUM x_33_x13_3_ v4_3) ∧
  (∀x_38_x14_1_ x_37_x14_2_ x_36_x14_3_ v.
     ASM_FP_TYPE (FPMovFromReg x_38_x14_1_ x_37_x14_2_ x_36_x14_3_) v ⇔
     ∃v3_1 v3_2 v3_3.
       v = Conv (SOME (TypeStamp «Fpmovfromreg» 65 13)) [v3_1; v3_2; v3_3] ∧ NUM x_38_x14_1_ v3_1 ∧
       NUM x_37_x14_2_ v3_2 ∧ NUM x_36_x14_3_ v3_3) ∧
  (∀x_40_x15_1_ x_39_x15_2_ v.
     ASM_FP_TYPE (FPToInt x_40_x15_1_ x_39_x15_2_) v ⇔
     ∃v2_1 v2_2. v = Conv (SOME (TypeStamp «Fptoint» 65 14)) [v2_1; v2_2] ∧ NUM x_40_x15_1_ v2_1 ∧ NUM x_39_x15_2_ v2_2) ∧
  ∀x_42_x16_1_ x_41_x16_2_ v.
    ASM_FP_TYPE (FPFromInt x_42_x16_1_ x_41_x16_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Fpfromint» 65 15)) [v1_1; v1_2] ∧ NUM x_42_x16_1_ v1_1 ∧ NUM x_41_x16_2_ v1_2 -/
def ASM_FP_TYPE : fp → semanticPrimitives.v → Prop
  | FPLess x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v16_1 v16_2 v16_3,
      v = Conv (some (TypeStamp (implode (lit "Fpless")) 65 0)) [v16_1, v16_2, v16_3] ∧
        NUM x_3_x1_1_ v16_1 ∧ NUM x_2_x1_2_ v16_2 ∧ NUM x_1_x1_3_ v16_3
  | FPLessEqual x_6_x2_1_ x_5_x2_2_ x_4_x2_3_, v =>
    ∃ v15_1 v15_2 v15_3,
      v = Conv (some (TypeStamp (implode (lit "Fplessequal")) 65 1)) [v15_1, v15_2, v15_3] ∧
        NUM x_6_x2_1_ v15_1 ∧ NUM x_5_x2_2_ v15_2 ∧ NUM x_4_x2_3_ v15_3
  | FPEqual x_9_x3_1_ x_8_x3_2_ x_7_x3_3_, v =>
    ∃ v14_1 v14_2 v14_3,
      v = Conv (some (TypeStamp (implode (lit "Fpequal")) 65 2)) [v14_1, v14_2, v14_3] ∧
        NUM x_9_x3_1_ v14_1 ∧ NUM x_8_x3_2_ v14_2 ∧ NUM x_7_x3_3_ v14_3
  | FPAbs x_11_x4_1_ x_10_x4_2_, v =>
    ∃ v13_1 v13_2,
      v = Conv (some (TypeStamp (implode (lit "Fpabs")) 65 3)) [v13_1, v13_2] ∧
        NUM x_11_x4_1_ v13_1 ∧ NUM x_10_x4_2_ v13_2
  | FPNeg x_13_x5_1_ x_12_x5_2_, v =>
    ∃ v12_1 v12_2,
      v = Conv (some (TypeStamp (implode (lit "Fpneg")) 65 4)) [v12_1, v12_2] ∧
        NUM x_13_x5_1_ v12_1 ∧ NUM x_12_x5_2_ v12_2
  | FPSqrt x_15_x6_1_ x_14_x6_2_, v =>
    ∃ v11_1 v11_2,
      v = Conv (some (TypeStamp (implode (lit "Fpsqrt")) 65 5)) [v11_1, v11_2] ∧
        NUM x_15_x6_1_ v11_1 ∧ NUM x_14_x6_2_ v11_2
  | FPAdd x_18_x7_1_ x_17_x7_2_ x_16_x7_3_, v =>
    ∃ v10_1 v10_2 v10_3,
      v = Conv (some (TypeStamp (implode (lit "Fpadd")) 65 6)) [v10_1, v10_2, v10_3] ∧
        NUM x_18_x7_1_ v10_1 ∧ NUM x_17_x7_2_ v10_2 ∧ NUM x_16_x7_3_ v10_3
  | FPSub x_21_x8_1_ x_20_x8_2_ x_19_x8_3_, v =>
    ∃ v9_1 v9_2 v9_3,
      v = Conv (some (TypeStamp (implode (lit "Fpsub")) 65 7)) [v9_1, v9_2, v9_3] ∧
        NUM x_21_x8_1_ v9_1 ∧ NUM x_20_x8_2_ v9_2 ∧ NUM x_19_x8_3_ v9_3
  | FPMul x_24_x9_1_ x_23_x9_2_ x_22_x9_3_, v =>
    ∃ v8_1 v8_2 v8_3,
      v = Conv (some (TypeStamp (implode (lit "Fpmul")) 65 8)) [v8_1, v8_2, v8_3] ∧
        NUM x_24_x9_1_ v8_1 ∧ NUM x_23_x9_2_ v8_2 ∧ NUM x_22_x9_3_ v8_3
  | FPDiv x_27_x10_1_ x_26_x10_2_ x_25_x10_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "Fpdiv")) 65 9)) [v7_1, v7_2, v7_3] ∧
        NUM x_27_x10_1_ v7_1 ∧ NUM x_26_x10_2_ v7_2 ∧ NUM x_25_x10_3_ v7_3
  | FPFma x_30_x11_1_ x_29_x11_2_ x_28_x11_3_, v =>
    ∃ v6_1 v6_2 v6_3,
      v = Conv (some (TypeStamp (implode (lit "Fpfma")) 65 10)) [v6_1, v6_2, v6_3] ∧
        NUM x_30_x11_1_ v6_1 ∧ NUM x_29_x11_2_ v6_2 ∧ NUM x_28_x11_3_ v6_3
  | FPMov x_32_x12_1_ x_31_x12_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Fpmov")) 65 11)) [v5_1, v5_2] ∧ NUM x_32_x12_1_ v5_1 ∧ NUM x_31_x12_2_ v5_2
  | FPMovToReg x_35_x13_1_ x_34_x13_2_ x_33_x13_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "Fpmovtoreg")) 65 12)) [v4_1, v4_2, v4_3] ∧
        NUM x_35_x13_1_ v4_1 ∧ NUM x_34_x13_2_ v4_2 ∧ NUM x_33_x13_3_ v4_3
  | FPMovFromReg x_38_x14_1_ x_37_x14_2_ x_36_x14_3_, v =>
    ∃ v3_1 v3_2 v3_3,
      v = Conv (some (TypeStamp (implode (lit "Fpmovfromreg")) 65 13)) [v3_1, v3_2, v3_3] ∧
        NUM x_38_x14_1_ v3_1 ∧ NUM x_37_x14_2_ v3_2 ∧ NUM x_36_x14_3_ v3_3
  | FPToInt x_40_x15_1_ x_39_x15_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Fptoint")) 65 14)) [v2_1, v2_2] ∧
        NUM x_40_x15_1_ v2_1 ∧ NUM x_39_x15_2_ v2_2
  | FPFromInt x_42_x16_1_ x_41_x16_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Fpfromint")) 65 15)) [v1_1, v1_2] ∧
        NUM x_42_x16_1_ v1_1 ∧ NUM x_41_x16_2_ v1_2

/- HOL4: (∀v. ASM_MEMOP_TYPE Load v ⇔ v = Conv (SOME (TypeStamp «Load» 63 0)) []) ∧
  (∀v. ASM_MEMOP_TYPE Load8 v ⇔ v = Conv (SOME (TypeStamp «Load8» 63 1)) []) ∧
  (∀v. ASM_MEMOP_TYPE Load16 v ⇔ v = Conv (SOME (TypeStamp «Load16» 63 2)) []) ∧
  (∀v. ASM_MEMOP_TYPE Load32 v ⇔ v = Conv (SOME (TypeStamp «Load32» 63 3)) []) ∧
  (∀v. ASM_MEMOP_TYPE Store v ⇔ v = Conv (SOME (TypeStamp «Store» 63 4)) []) ∧
  (∀v. ASM_MEMOP_TYPE Store8 v ⇔ v = Conv (SOME (TypeStamp «Store8» 63 5)) []) ∧
  (∀v. ASM_MEMOP_TYPE Store16 v ⇔ v = Conv (SOME (TypeStamp «Store16» 63 6)) []) ∧
  ∀v. ASM_MEMOP_TYPE Store32 v ⇔ v = Conv (SOME (TypeStamp «Store32» 63 7)) [] -/
def ASM_MEMOP_TYPE : memop → semanticPrimitives.v → Prop
  | Load, v => v = Conv (some (TypeStamp (implode (lit "Load")) 63 0)) []
  | Load8, v => v = Conv (some (TypeStamp (implode (lit "Load8")) 63 1)) []
  | Load16, v => v = Conv (some (TypeStamp (implode (lit "Load16")) 63 2)) []
  | Load32, v => v = Conv (some (TypeStamp (implode (lit "Load32")) 63 3)) []
  | Store, v => v = Conv (some (TypeStamp (implode (lit "Store")) 63 4)) []
  | Store8, v => v = Conv (some (TypeStamp (implode (lit "Store8")) 63 5)) []
  | Store16, v => v = Conv (some (TypeStamp (implode (lit "Store16")) 63 6)) []
  | Store32, v => v = Conv (some (TypeStamp (implode (lit "Store32")) 63 7)) []

/- HOL4: (∀v. ASM_INST_TYPE Skip v ⇔ v = Conv (SOME (TypeStamp «Skip» 66 0)) []) ∧
  (∀x_2_x2_1_ x_1_x2_2_ v.
     ASM_INST_TYPE (Const x_2_x2_1_ x_1_x2_2_) v ⇔
     ∃v4_1 v4_2. v = Conv (SOME (TypeStamp «Const_1» 66 1)) [v4_1; v4_2] ∧ NUM x_2_x2_1_ v4_1 ∧ INT x_1_x2_2_ v4_2) ∧
  (∀x_3_x3_1_ v.
     ASM_INST_TYPE (Arith x_3_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Arith» 66 2)) [v3_1] ∧ ASM_ARITH_TYPE x_3_x3_1_ v3_1) ∧
  (∀x_6_x4_1_ x_5_x4_2_ x_4_x4_3_ v.
     ASM_INST_TYPE (Mem x_6_x4_1_ x_5_x4_2_ x_4_x4_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Mem» 66 3)) [v2_1; v2_2; v2_3] ∧ ASM_MEMOP_TYPE x_6_x4_1_ v2_1 ∧ NUM x_5_x4_2_ v2_2 ∧
       ASM_ADDR_TYPE x_4_x4_3_ v2_3) ∧
  ∀x_7_x5_1_ v.
    ASM_INST_TYPE (FP x_7_x5_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Fp» 66 4)) [v1_1] ∧ ASM_FP_TYPE x_7_x5_1_ v1_1 -/
def ASM_INST_TYPE : inst → semanticPrimitives.v → Prop
  | Skip, v => v = Conv (some (TypeStamp (implode (lit "Skip")) 66 0)) []
  | Const x_2_x2_1_ x_1_x2_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Const_1")) 66 1)) [v4_1, v4_2] ∧ NUM x_2_x2_1_ v4_1 ∧ INT x_1_x2_2_ v4_2
  | Arith x_3_x3_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Arith")) 66 2)) [v3_1] ∧ ASM_ARITH_TYPE x_3_x3_1_ v3_1
  | Mem x_6_x4_1_ x_5_x4_2_ x_4_x4_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Mem")) 66 3)) [v2_1, v2_2, v2_3] ∧
        ASM_MEMOP_TYPE x_6_x4_1_ v2_1 ∧ NUM x_5_x4_2_ v2_2 ∧ ASM_ADDR_TYPE x_4_x4_3_ v2_3
  | FP x_7_x5_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Fp")) 66 4)) [v1_1] ∧ ASM_FP_TYPE x_7_x5_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     ASM_ASM_TYPE (Inst x_1_x1_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Inst» 67 0)) [v6_1] ∧ ASM_INST_TYPE x_1_x1_1_ v6_1) ∧
  (∀x_2_x2_1_ v.
     ASM_ASM_TYPE (Jump x_2_x2_1_) v ⇔ ∃v5_1. v = Conv (SOME (TypeStamp «Jump_1» 67 1)) [v5_1] ∧ INT x_2_x2_1_ v5_1) ∧
  (∀x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_ v.
     ASM_ASM_TYPE (JumpCmp x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4.
       v = Conv (SOME (TypeStamp «Jumpcmp» 67 2)) [v4_1; v4_2; v4_3; v4_4] ∧ ASM_CMP_TYPE x_6_x3_1_ v4_1 ∧
       NUM x_5_x3_2_ v4_2 ∧ ASM_REG_IMM_TYPE x_4_x3_3_ v4_3 ∧ INT x_3_x3_4_ v4_4) ∧
  (∀x_7_x4_1_ v.
     ASM_ASM_TYPE (Call x_7_x4_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Call» 67 3)) [v3_1] ∧ INT x_7_x4_1_ v3_1) ∧
  (∀x_8_x5_1_ v.
     ASM_ASM_TYPE (JumpReg x_8_x5_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Jumpreg» 67 4)) [v2_1] ∧ NUM x_8_x5_1_ v2_1) ∧
  ∀x_10_x6_1_ x_9_x6_2_ v.
    ASM_ASM_TYPE (Loc x_10_x6_1_ x_9_x6_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Loc» 67 5)) [v1_1; v1_2] ∧ NUM x_10_x6_1_ v1_1 ∧ INT x_9_x6_2_ v1_2 -/
def ASM_ASM_TYPE : asm → semanticPrimitives.v → Prop
  | Inst x_1_x1_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Inst")) 67 0)) [v6_1] ∧ ASM_INST_TYPE x_1_x1_1_ v6_1
  | Jump x_2_x2_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Jump_1")) 67 1)) [v5_1] ∧ INT x_2_x2_1_ v5_1
  | JumpCmp x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ x_3_x3_4_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4,
      v = Conv (some (TypeStamp (implode (lit "Jumpcmp")) 67 2)) [v4_1, v4_2, v4_3, v4_4] ∧
        ASM_CMP_TYPE x_6_x3_1_ v4_1 ∧ NUM x_5_x3_2_ v4_2 ∧ ASM_REG_IMM_TYPE x_4_x3_3_ v4_3 ∧ INT x_3_x3_4_ v4_4
  | Call x_7_x4_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Call")) 67 3)) [v3_1] ∧ INT x_7_x4_1_ v3_1
  | JumpReg x_8_x5_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Jumpreg")) 67 4)) [v2_1] ∧ NUM x_8_x5_1_ v2_1
  | Loc x_10_x6_1_ x_9_x6_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Loc")) 67 5)) [v1_1, v1_2] ∧ NUM x_10_x6_1_ v1_1 ∧ INT x_9_x6_2_ v1_2

/- HOL4: ∀x_16_x1_1_ x_15_x1_2_ x_14_x1_3_ x_13_x1_4_ x_12_x1_5_ x_11_x1_6_ x_10_x1_7_ x_9_x1_8_ x_8_x1_9_ x_7_x1_10_
      x_6_x1_11_ x_5_x1_12_ x_4_x1_13_ x_3_x1_14_ x_2_x1_15_ x_1_x1_16_ v.
    ASM_ASM_CONFIG_TYPE
      (asm_config x_16_x1_1_ x_15_x1_2_ x_14_x1_3_ x_13_x1_4_ x_12_x1_5_ x_11_x1_6_ x_10_x1_7_ x_9_x1_8_ x_8_x1_9_
         x_7_x1_10_ x_6_x1_11_ x_5_x1_12_ x_4_x1_13_ x_3_x1_14_ x_2_x1_15_ x_1_x1_16_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16.
      v =
      Conv (SOME (TypeStamp «Recordtypeasm_config» 69 0))
        [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10; v1_11; v1_12; v1_13; v1_14; v1_15; v1_16] ∧
      ASM_ARCHITECTURE_TYPE x_16_x1_1_ v1_1 ∧ (ASM_ASM_TYPE --> LIST_TYPE WORD8) x_15_x1_2_ v1_2 ∧
      BOOL x_14_x1_3_ v1_3 ∧ NUM x_13_x1_4_ v1_4 ∧ OPTION_TYPE NUM x_12_x1_5_ v1_5 ∧ LIST_TYPE NUM x_11_x1_6_ v1_6 ∧
      NUM x_10_x1_7_ v1_7 ∧ NUM x_9_x1_8_ v1_8 ∧ BOOL x_8_x1_9_ v1_9 ∧
      (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) x_7_x1_10_ v1_10 ∧ PAIR_TYPE INT INT x_6_x1_11_ v1_11 ∧
      PAIR_TYPE INT INT x_5_x1_12_ v1_12 ∧ PAIR_TYPE INT INT x_4_x1_13_ v1_13 ∧ PAIR_TYPE INT INT x_3_x1_14_ v1_14 ∧
      PAIR_TYPE INT INT x_2_x1_15_ v1_15 ∧ PAIR_TYPE INT INT x_1_x1_16_ v1_16 -/
def ASM_ASM_CONFIG_TYPE : asm_config → semanticPrimitives.v → Prop
  | {
  ISA := x_16_x1_1_, encode := x_15_x1_2_, big_endian := x_14_x1_3_, code_alignment := x_13_x1_4_,
  link_reg := x_12_x1_5_, avoid_regs := x_11_x1_6_, reg_count := x_10_x1_7_, fp_reg_count := x_9_x1_8_,
  two_reg_arith := x_8_x1_9_, valid_imm := x_7_x1_10_, addr_offset := x_6_x1_11_, hw_offset := x_5_x1_12_,
  byte_offset := x_4_x1_13_, jump_offset := x_3_x1_14_, cjump_offset := x_2_x1_15_, loc_offset := x_1_x1_16_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypeasm_config")) 69 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12, v1_13, v1_14, v1_15, v1_16] ∧
        ASM_ARCHITECTURE_TYPE x_16_x1_1_ v1_1 ∧
          Arrow ASM_ASM_TYPE (LIST_TYPE WORD) x_15_x1_2_ v1_2 ∧
            BOOL x_14_x1_3_ v1_3 ∧
              NUM x_13_x1_4_ v1_4 ∧
                OPTION_TYPE NUM x_12_x1_5_ v1_5 ∧
                  LIST_TYPE NUM x_11_x1_6_ v1_6 ∧
                    NUM x_10_x1_7_ v1_7 ∧
                      NUM x_9_x1_8_ v1_8 ∧
                        BOOL x_8_x1_9_ v1_9 ∧
                          Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL) x_7_x1_10_ v1_10 ∧
                            PAIR_TYPE INT INT x_6_x1_11_ v1_11 ∧
                              PAIR_TYPE INT INT x_5_x1_12_ v1_12 ∧
                                PAIR_TYPE INT INT x_4_x1_13_ v1_13 ∧
                                  PAIR_TYPE INT INT x_3_x1_14_ v1_14 ∧
                                    PAIR_TYPE INT INT x_2_x1_15_ v1_15 ∧ PAIR_TYPE INT INT x_1_x1_16_ v1_16

end ag32Prog

namespace ag32Prog
open HOL
open ag32 (enc encShift funcT funcT2num instruction reg_immT ri2bits shiftT shiftT2num)
open ag32_target (ag32_encode ag32_encode1)

/- HOL4: ri2bits ri = case ri of Imm v => 64w ‖ w2w v | Reg i => w2w i -/
theorem ri2bits_eq (ri : reg_immT) :
    ri2bits ri =
      match ri with
      | .Imm v => word_or (n2w 64) (w2w v)
      | .Reg i => w2w i := by
  cases ri with
  | Imm v =>
    rw [ri2bits, Aux.M16PartY.concatShift_fin, Aux.dimindex_fin 6 (by decide),
      Aux.M16PartY.flagOne]
  | Reg i =>
    rw [ri2bits, Aux.M16PartY.concatShift_fin, Aux.M16PartY.flagZero]

/- HOL4: enc (func,w,a,b,opc') = w2w (ri2bits w) ≪ 25 ‖ w2w (ri2bits a) ≪ 17 ‖ w2w (ri2bits b) ≪ 10 ‖ w2w (n2w (funcT2num func)) ≪ 6 ‖ w2w opc' -/
theorem enc_eq (func : funcT) (w : reg_immT) (a : reg_immT) (b : reg_immT) (opc' : word (Fin 6)) :
    enc (func, w, a, b, opc') =
      word_or (word_lsl (w2w (ri2bits w)) 25)
        (word_or (word_lsl (w2w (ri2bits a)) 17)
          (word_or (word_lsl (w2w (ri2bits b)) 10)
            (word_or (word_lsl (w2w (n2w (funcT2num func) : word (Fin 4))) 6) (w2w opc')))) := by
  exact Aux.M16PartY.pack _ _ _ _ _

/- HOL4: encShift (sh,w,a,b,opc') = w2w (ri2bits w) ≪ 25 ‖ w2w (ri2bits a) ≪ 17 ‖ w2w (ri2bits b) ≪ 10 ‖ w2w (n2w (shiftT2num sh)) ≪ 6 ‖ w2w opc' -/
theorem encShift_eq (sh : shiftT) (w : reg_immT) (a : reg_immT) (b : reg_immT) (opc' : word (Fin 6)) :
    encShift (sh, w, a, b, opc') =
      word_or (word_lsl (w2w (ri2bits w)) 25)
        (word_or (word_lsl (w2w (ri2bits a)) 17)
          (word_or (word_lsl (w2w (ri2bits b)) 10)
            (word_or (word_lsl (w2w (n2w (shiftT2num sh) : word (Fin 4))) 6) (w2w opc')))) := by
  exact Aux.M16PartY.pack _ _ _ _ _

/- HOL4: v2w [b] = if b then 1w else 0w -/
theorem v2w_sing (b : Prop) : (v2w [b] : word (Fin 1)) = if b then n2w 1 else n2w 0 := by
  by_cases h : b <;> simp [v2w, h]

/- HOL4: ag32_encode [] = [] ∧ ag32_encode (x::xs) = ag32_encode1 x ++ ag32_encode xs -/
theorem ag32_encode_eq (x : instruction) (xs : List instruction) :
    ag32_encode [] = [] ∧ ag32_encode (x :: xs) = APPEND (ag32_encode1 x) (ag32_encode xs) := by
  simp [ag32_encode, C, LIST_BIND, FLAT, APPEND]

/- HOL4: word_msb w ⇔ word_bit (dimindex (:α) − 1) w -/
theorem word_msb_word_bit {α : Type} (w : word α) : word_msb w = word_bit (dimindex α - 1) w := by
  simp [word_msb, word_bit]

/- HOL4: -w = 0w − w -/
theorem word_neg {α : Type} (w : word α) : word_2comp w = word_sub (n2w 0) w := by
  exact (BitVec.zero_sub w).symm

end ag32Prog
