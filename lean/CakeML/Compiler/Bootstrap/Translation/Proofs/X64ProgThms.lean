import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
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
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog3
import CakeML.Replay.X64Proofs3
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace x64Prog
open HOL
open ag32Prog (ASM_ASM_TYPE)
open asm (asm)
open ml_translator (Arrow INT LIST_TYPE NUM WORD)
open semanticPrimitives (v)
open x64_target (x64_enc)

/- HOL4: (ASM_ASM_TYPE --> LIST_TYPE WORD8) x64_enc x64_enc_v -/
theorem x64_enc_v_thm : Arrow ASM_ASM_TYPE (LIST_TYPE WORD) x64_enc x64_enc_v := by replayed

/- HOL4: LIST_TYPE WORD8 x64_enc_Skip x64_enc_skip_v -/
theorem x64_enc_skip_v_thm : LIST_TYPE WORD x64_enc_Skip x64_enc_skip_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Store x64_enc_mem_store_v -/
theorem x64_enc_mem_store_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Store x64_enc_mem_store_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Store8 x64_enc_mem_store8_v -/
theorem x64_enc_mem_store8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Store8 x64_enc_mem_store8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Store32 x64_enc_mem_store32_v -/
theorem x64_enc_mem_store32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Store32 x64_enc_mem_store32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Store16 x64_enc_mem_store16_v -/
theorem x64_enc_mem_store16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Store16 x64_enc_mem_store16_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Load x64_enc_mem_load_v -/
theorem x64_enc_mem_load_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Load x64_enc_mem_load_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Load8 x64_enc_mem_load8_v -/
theorem x64_enc_mem_load8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Load8 x64_enc_mem_load8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Load32 x64_enc_mem_load32_v -/
theorem x64_enc_mem_load32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Load32 x64_enc_mem_load32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_Mem_Load16 x64_enc_mem_load16_v -/
theorem x64_enc_mem_load16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_Mem_Load16 x64_enc_mem_load16_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Loc x64_enc_loc_v -/
theorem x64_enc_loc_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Loc x64_enc_loc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8) x64_enc_JumpReg x64_enc_jumpreg_v -/
theorem x64_enc_jumpreg_v_thm : Arrow NUM (LIST_TYPE WORD) x64_enc_JumpReg x64_enc_jumpreg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Test_Reg x64_enc_jumpcmp_test_reg_v -/
theorem x64_enc_jumpcmp_test_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Test_Reg x64_enc_jumpcmp_test_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Test_Imm x64_enc_jumpcmp_test_imm_v -/
theorem x64_enc_jumpcmp_test_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Test_Imm x64_enc_jumpcmp_test_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotTest_Reg x64_enc_jumpcmp_nottest_reg_v -/
theorem x64_enc_jumpcmp_nottest_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotTest_Reg x64_enc_jumpcmp_nottest_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotTest_Imm x64_enc_jumpcmp_nottest_imm_v -/
theorem x64_enc_jumpcmp_nottest_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotTest_Imm x64_enc_jumpcmp_nottest_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotLower_Reg x64_enc_jumpcmp_notlower_reg_v -/
theorem x64_enc_jumpcmp_notlower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotLower_Reg x64_enc_jumpcmp_notlower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotLower_Imm x64_enc_jumpcmp_notlower_imm_v -/
theorem x64_enc_jumpcmp_notlower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotLower_Imm x64_enc_jumpcmp_notlower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotLess_Reg x64_enc_jumpcmp_notless_reg_v -/
theorem x64_enc_jumpcmp_notless_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotLess_Reg x64_enc_jumpcmp_notless_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotLess_Imm x64_enc_jumpcmp_notless_imm_v -/
theorem x64_enc_jumpcmp_notless_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotLess_Imm x64_enc_jumpcmp_notless_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotEqual_Reg x64_enc_jumpcmp_notequal_reg_v -/
theorem x64_enc_jumpcmp_notequal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotEqual_Reg x64_enc_jumpcmp_notequal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_NotEqual_Imm x64_enc_jumpcmp_notequal_imm_v -/
theorem x64_enc_jumpcmp_notequal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_NotEqual_Imm x64_enc_jumpcmp_notequal_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Lower_Reg x64_enc_jumpcmp_lower_reg_v -/
theorem x64_enc_jumpcmp_lower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Lower_Reg x64_enc_jumpcmp_lower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Lower_Imm x64_enc_jumpcmp_lower_imm_v -/
theorem x64_enc_jumpcmp_lower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Lower_Imm x64_enc_jumpcmp_lower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Less_Reg x64_enc_jumpcmp_less_reg_v -/
theorem x64_enc_jumpcmp_less_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Less_Reg x64_enc_jumpcmp_less_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Less_Imm x64_enc_jumpcmp_less_imm_v -/
theorem x64_enc_jumpcmp_less_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Less_Imm x64_enc_jumpcmp_less_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Equal_Reg x64_enc_jumpcmp_equal_reg_v -/
theorem x64_enc_jumpcmp_equal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Equal_Reg x64_enc_jumpcmp_equal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) x64_enc_JumpCmp_Equal_Imm x64_enc_jumpcmp_equal_imm_v -/
theorem x64_enc_jumpcmp_equal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) x64_enc_JumpCmp_Equal_Imm x64_enc_jumpcmp_equal_imm_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) x64_enc_Jump x64_enc_jump_v -/
theorem x64_enc_jump_v_thm : Arrow INT (LIST_TYPE WORD) x64_enc_Jump x64_enc_jump_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPToInt x64_enc_fptoint_v -/
theorem x64_enc_fptoint_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPToInt x64_enc_fptoint_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPSub x64_enc_fpsub_v -/
theorem x64_enc_fpsub_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPSub x64_enc_fpsub_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPSqrt x64_enc_fpsqrt_v -/
theorem x64_enc_fpsqrt_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPSqrt x64_enc_fpsqrt_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPNeg x64_enc_fpneg_v -/
theorem x64_enc_fpneg_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPNeg x64_enc_fpneg_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPMul x64_enc_fpmul_v -/
theorem x64_enc_fpmul_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPMul x64_enc_fpmul_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPMovToReg x64_enc_fpmovtoreg_v -/
theorem x64_enc_fpmovtoreg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPMovToReg x64_enc_fpmovtoreg_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPMovFromReg x64_enc_fpmovfromreg_v -/
theorem x64_enc_fpmovfromreg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPMovFromReg x64_enc_fpmovfromreg_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPMov x64_enc_fpmov_v -/
theorem x64_enc_fpmov_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPMov x64_enc_fpmov_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPLessEqual x64_enc_fplessequal_v -/
theorem x64_enc_fplessequal_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_FPLessEqual x64_enc_fplessequal_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPLess x64_enc_fpless_v -/
theorem x64_enc_fpless_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_FPLess x64_enc_fpless_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPFromInt x64_enc_fpfromint_v -/
theorem x64_enc_fpfromint_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPFromInt x64_enc_fpfromint_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPEqual x64_enc_fpequal_v -/
theorem x64_enc_fpequal_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_FPEqual x64_enc_fpequal_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPDiv x64_enc_fpdiv_v -/
theorem x64_enc_fpdiv_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPDiv x64_enc_fpdiv_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPAdd x64_enc_fpadd_v -/
theorem x64_enc_fpadd_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPAdd x64_enc_fpadd_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_FPAbs x64_enc_fpabs_v -/
theorem x64_enc_fpabs_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_FPAbs x64_enc_fpabs_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Const x64_enc_const_v -/
theorem x64_enc_const_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Const x64_enc_const_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) x64_enc_Call x64_enc_call_v -/
theorem x64_enc_call_v_thm : Arrow INT (LIST_TYPE WORD) x64_enc_Call x64_enc_call_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Xor_Reg x64_enc_arith_xor_reg_v -/
theorem x64_enc_arith_xor_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Xor_Reg x64_enc_arith_xor_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Xor_Imm x64_enc_arith_xor_imm_v -/
theorem x64_enc_arith_xor_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Xor_Imm x64_enc_arith_xor_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_SubOverflow x64_enc_arith_suboverflow_v -/
theorem x64_enc_arith_suboverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_Arith_SubOverflow x64_enc_arith_suboverflow_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Sub_Reg x64_enc_arith_sub_reg_v -/
theorem x64_enc_arith_sub_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Sub_Reg x64_enc_arith_sub_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Sub_Imm x64_enc_arith_sub_imm_v -/
theorem x64_enc_arith_sub_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Sub_Imm x64_enc_arith_sub_imm_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Ror_Reg x64_enc_arith_ror_reg_v -/
theorem x64_enc_arith_ror_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Ror_Reg x64_enc_arith_ror_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Ror_Imm x64_enc_arith_ror_imm_v -/
theorem x64_enc_arith_ror_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Ror_Imm x64_enc_arith_ror_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Or_Reg x64_enc_arith_or_reg_v -/
theorem x64_enc_arith_or_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_Arith_Or_Reg x64_enc_arith_or_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Or_Imm x64_enc_arith_or_imm_v -/
theorem x64_enc_arith_or_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Or_Imm x64_enc_arith_or_imm_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Lsr_Reg x64_enc_arith_lsr_reg_v -/
theorem x64_enc_arith_lsr_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Lsr_Reg x64_enc_arith_lsr_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Lsr_Imm x64_enc_arith_lsr_imm_v -/
theorem x64_enc_arith_lsr_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Lsr_Imm x64_enc_arith_lsr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Lsl_Reg x64_enc_arith_lsl_reg_v -/
theorem x64_enc_arith_lsl_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Lsl_Reg x64_enc_arith_lsl_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Lsl_Imm x64_enc_arith_lsl_imm_v -/
theorem x64_enc_arith_lsl_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Lsl_Imm x64_enc_arith_lsl_imm_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8) x64_enc_Arith_LongMul x64_enc_arith_longmul_v -/
theorem x64_enc_arith_longmul_v_thm :
    Arrow NUM (LIST_TYPE WORD) x64_enc_Arith_LongMul x64_enc_arith_longmul_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8) x64_enc_Arith_LongDiv x64_enc_arith_longdiv_v -/
theorem x64_enc_arith_longdiv_v_thm :
    Arrow NUM (LIST_TYPE WORD) x64_enc_Arith_LongDiv x64_enc_arith_longdiv_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Div x64_enc_arith_div_v -/
theorem x64_enc_arith_div_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_Arith_Div x64_enc_arith_div_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Asr_Reg x64_enc_arith_asr_reg_v -/
theorem x64_enc_arith_asr_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Asr_Reg x64_enc_arith_asr_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Asr_Imm x64_enc_arith_asr_imm_v -/
theorem x64_enc_arith_asr_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Asr_Imm x64_enc_arith_asr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_And_Reg x64_enc_arith_and_reg_v -/
theorem x64_enc_arith_and_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_And_Reg x64_enc_arith_and_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_And_Imm x64_enc_arith_and_imm_v -/
theorem x64_enc_arith_and_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_And_Imm x64_enc_arith_and_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_AddOverflow x64_enc_arith_addoverflow_v -/
theorem x64_enc_arith_addoverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_Arith_AddOverflow x64_enc_arith_addoverflow_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_AddCarry x64_enc_arith_addcarry_v -/
theorem x64_enc_arith_addcarry_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) x64_enc_Arith_AddCarry x64_enc_arith_addcarry_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) x64_enc_Arith_Add_Reg x64_enc_arith_add_reg_v -/
theorem x64_enc_arith_add_reg_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) x64_enc_Arith_Add_Reg x64_enc_arith_add_reg_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) x64_enc_Arith_Add_Imm x64_enc_arith_add_imm_v -/
theorem x64_enc_arith_add_imm_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE WORD)) x64_enc_Arith_Add_Imm x64_enc_arith_add_imm_v := by replayed

/- HOL4: ASM_ASM_CONFIG_TYPE x64_config x64_config_v -/
theorem x64_config_v_thm : ag32Prog.ASM_ASM_CONFIG_TYPE x64_target.x64_config x64_config_v := by replayed

end x64Prog
