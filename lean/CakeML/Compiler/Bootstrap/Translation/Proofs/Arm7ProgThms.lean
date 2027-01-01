import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.L3MachineCode.Arm.Model.Arm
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
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog4
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog5
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog6
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog7
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog8
import CakeML.Replay.Arm7Proofs5
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace arm7Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE ASM_ASM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE)
open arm (EncodeARMImmediate)
open arm7_target (arm7_config arm7_enc arm7_valid_imm valid_immediate)
open asm (asm asm_config binop cmp)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM WORD)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (WORD --> WORD --> BOOL) $<= word_le_v -/
theorem word_le_v_thm :
    Arrow (WORD : word (Fin 32) → v → Prop) (Arrow WORD BOOL : (word (Fin 32) → Prop) → v → Prop) word_le word_le_v := by replayed

/- HOL4: (WORD --> BOOL) valid_immediate valid_immediate_v -/
theorem valid_immediate_v_thm : Arrow WORD BOOL valid_immediate valid_immediate_v := by replayed

/- HOL4: (LIST_TYPE b --> (b --> LIST_TYPE a) --> LIST_TYPE a) LIST_BIND list_bind_v -/
theorem list_bind_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow (Arrow b (LIST_TYPE a)) (LIST_TYPE a)) LIST_BIND list_bind_v := by replayed

/- HOL4: (WORD --> OPTION_TYPE WORD) EncodeARMImmediate encodearmimmediate_v -/
theorem encodearmimmediate_v_thm : Arrow WORD (OPTION_TYPE WORD) EncodeARMImmediate encodearmimmediate_v := by replayed

/- HOL4: (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) arm7_valid_imm arm7_valid_imm_v -/
theorem arm7_valid_imm_v_thm :
    Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL) arm7_valid_imm arm7_valid_imm_v := by replayed

/- HOL4: (ASM_ASM_TYPE --> LIST_TYPE WORD8) arm7_enc arm7_enc_v -/
theorem arm7_enc_v_thm : Arrow ASM_ASM_TYPE (LIST_TYPE WORD) arm7_enc arm7_enc_v := by replayed

/- HOL4: LIST_TYPE WORD8 arm7_enc_Skip arm7_enc_skip_v -/
theorem arm7_enc_skip_v_thm : LIST_TYPE WORD arm7_enc_Skip arm7_enc_skip_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Store arm7_enc_mem_store_v -/
theorem arm7_enc_mem_store_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Store arm7_enc_mem_store_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Store8 arm7_enc_mem_store8_v -/
theorem arm7_enc_mem_store8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Store8 arm7_enc_mem_store8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Store32 arm7_enc_mem_store32_v -/
theorem arm7_enc_mem_store32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Store32 arm7_enc_mem_store32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Store16 arm7_enc_mem_store16_v -/
theorem arm7_enc_mem_store16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Store16 arm7_enc_mem_store16_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Load arm7_enc_mem_load_v -/
theorem arm7_enc_mem_load_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Load arm7_enc_mem_load_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Load8 arm7_enc_mem_load8_v -/
theorem arm7_enc_mem_load8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Load8 arm7_enc_mem_load8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Load32 arm7_enc_mem_load32_v -/
theorem arm7_enc_mem_load32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Load32 arm7_enc_mem_load32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Mem_Load16 arm7_enc_mem_load16_v -/
theorem arm7_enc_mem_load16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Mem_Load16 arm7_enc_mem_load16_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Loc arm7_enc_loc_v -/
theorem arm7_enc_loc_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) arm7_enc_Loc arm7_enc_loc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8) arm7_enc_JumpReg arm7_enc_jumpreg_v -/
theorem arm7_enc_jumpreg_v_thm : Arrow NUM (LIST_TYPE WORD) arm7_enc_JumpReg arm7_enc_jumpreg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Test_Reg arm7_enc_jumpcmp_test_reg_v -/
theorem arm7_enc_jumpcmp_test_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Test_Reg arm7_enc_jumpcmp_test_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Test_Imm arm7_enc_jumpcmp_test_imm_v -/
theorem arm7_enc_jumpcmp_test_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Test_Imm arm7_enc_jumpcmp_test_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotTest_Reg arm7_enc_jumpcmp_nottest_reg_v -/
theorem arm7_enc_jumpcmp_nottest_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotTest_Reg arm7_enc_jumpcmp_nottest_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotTest_Imm arm7_enc_jumpcmp_nottest_imm_v -/
theorem arm7_enc_jumpcmp_nottest_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotTest_Imm arm7_enc_jumpcmp_nottest_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotLower_Reg arm7_enc_jumpcmp_notlower_reg_v -/
theorem arm7_enc_jumpcmp_notlower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotLower_Reg arm7_enc_jumpcmp_notlower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotLower_Imm arm7_enc_jumpcmp_notlower_imm_v -/
theorem arm7_enc_jumpcmp_notlower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotLower_Imm arm7_enc_jumpcmp_notlower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotLess_Reg arm7_enc_jumpcmp_notless_reg_v -/
theorem arm7_enc_jumpcmp_notless_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotLess_Reg arm7_enc_jumpcmp_notless_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotLess_Imm arm7_enc_jumpcmp_notless_imm_v -/
theorem arm7_enc_jumpcmp_notless_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotLess_Imm arm7_enc_jumpcmp_notless_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotEqual_Reg arm7_enc_jumpcmp_notequal_reg_v -/
theorem arm7_enc_jumpcmp_notequal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotEqual_Reg arm7_enc_jumpcmp_notequal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_NotEqual_Imm arm7_enc_jumpcmp_notequal_imm_v -/
theorem arm7_enc_jumpcmp_notequal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_NotEqual_Imm arm7_enc_jumpcmp_notequal_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Lower_Reg arm7_enc_jumpcmp_lower_reg_v -/
theorem arm7_enc_jumpcmp_lower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Lower_Reg arm7_enc_jumpcmp_lower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Lower_Imm arm7_enc_jumpcmp_lower_imm_v -/
theorem arm7_enc_jumpcmp_lower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Lower_Imm arm7_enc_jumpcmp_lower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Less_Reg arm7_enc_jumpcmp_less_reg_v -/
theorem arm7_enc_jumpcmp_less_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Less_Reg arm7_enc_jumpcmp_less_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Less_Imm arm7_enc_jumpcmp_less_imm_v -/
theorem arm7_enc_jumpcmp_less_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Less_Imm arm7_enc_jumpcmp_less_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Equal_Reg arm7_enc_jumpcmp_equal_reg_v -/
theorem arm7_enc_jumpcmp_equal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Equal_Reg arm7_enc_jumpcmp_equal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm7_enc_JumpCmp_Equal_Imm arm7_enc_jumpcmp_equal_imm_v -/
theorem arm7_enc_jumpcmp_equal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm7_enc_JumpCmp_Equal_Imm arm7_enc_jumpcmp_equal_imm_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) arm7_enc_Jump arm7_enc_jump_v -/
theorem arm7_enc_jump_v_thm : Arrow INT (LIST_TYPE WORD) arm7_enc_Jump arm7_enc_jump_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPToInt arm7_enc_fptoint_v -/
theorem arm7_enc_fptoint_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPToInt arm7_enc_fptoint_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPSub arm7_enc_fpsub_v -/
theorem arm7_enc_fpsub_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPSub arm7_enc_fpsub_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPSqrt arm7_enc_fpsqrt_v -/
theorem arm7_enc_fpsqrt_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPSqrt arm7_enc_fpsqrt_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPNeg arm7_enc_fpneg_v -/
theorem arm7_enc_fpneg_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPNeg arm7_enc_fpneg_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPMul arm7_enc_fpmul_v -/
theorem arm7_enc_fpmul_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPMul arm7_enc_fpmul_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPMovToReg arm7_enc_fpmovtoreg_v -/
theorem arm7_enc_fpmovtoreg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPMovToReg arm7_enc_fpmovtoreg_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPMovFromReg arm7_enc_fpmovfromreg_v -/
theorem arm7_enc_fpmovfromreg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPMovFromReg arm7_enc_fpmovfromreg_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPMov arm7_enc_fpmov_v -/
theorem arm7_enc_fpmov_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPMov arm7_enc_fpmov_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPLessEqual arm7_enc_fplessequal_v -/
theorem arm7_enc_fplessequal_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPLessEqual arm7_enc_fplessequal_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPLess arm7_enc_fpless_v -/
theorem arm7_enc_fpless_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPLess arm7_enc_fpless_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPFromInt arm7_enc_fpfromint_v -/
theorem arm7_enc_fpfromint_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPFromInt arm7_enc_fpfromint_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPFma arm7_enc_fpfma_v -/
theorem arm7_enc_fpfma_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPFma arm7_enc_fpfma_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPEqual arm7_enc_fpequal_v -/
theorem arm7_enc_fpequal_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPEqual arm7_enc_fpequal_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPDiv arm7_enc_fpdiv_v -/
theorem arm7_enc_fpdiv_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPDiv arm7_enc_fpdiv_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPAdd arm7_enc_fpadd_v -/
theorem arm7_enc_fpadd_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_FPAdd arm7_enc_fpadd_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_FPAbs arm7_enc_fpabs_v -/
theorem arm7_enc_fpabs_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE WORD)) arm7_enc_FPAbs arm7_enc_fpabs_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Const arm7_enc_const_v -/
theorem arm7_enc_const_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) arm7_enc_Const arm7_enc_const_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) arm7_enc_Call arm7_enc_call_v -/
theorem arm7_enc_call_v_thm : Arrow INT (LIST_TYPE WORD) arm7_enc_Call arm7_enc_call_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Xor_Reg arm7_enc_arith_xor_reg_v -/
theorem arm7_enc_arith_xor_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Xor_Reg arm7_enc_arith_xor_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Xor_Imm arm7_enc_arith_xor_imm_v -/
theorem arm7_enc_arith_xor_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Xor_Imm arm7_enc_arith_xor_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_SubOverflow arm7_enc_arith_suboverflow_v -/
theorem arm7_enc_arith_suboverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_SubOverflow arm7_enc_arith_suboverflow_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Sub_Reg arm7_enc_arith_sub_reg_v -/
theorem arm7_enc_arith_sub_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Sub_Reg arm7_enc_arith_sub_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Sub_Imm arm7_enc_arith_sub_imm_v -/
theorem arm7_enc_arith_sub_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Sub_Imm arm7_enc_arith_sub_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Ror_Reg arm7_enc_arith_ror_reg_v -/
theorem arm7_enc_arith_ror_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Ror_Reg arm7_enc_arith_ror_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Ror_Imm arm7_enc_arith_ror_imm_v -/
theorem arm7_enc_arith_ror_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Ror_Imm arm7_enc_arith_ror_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Or_Reg arm7_enc_arith_or_reg_v -/
theorem arm7_enc_arith_or_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Or_Reg arm7_enc_arith_or_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Or_Imm arm7_enc_arith_or_imm_v -/
theorem arm7_enc_arith_or_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Or_Imm arm7_enc_arith_or_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Lsr_Reg arm7_enc_arith_lsr_reg_v -/
theorem arm7_enc_arith_lsr_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Lsr_Reg arm7_enc_arith_lsr_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Lsr_Imm arm7_enc_arith_lsr_imm_v -/
theorem arm7_enc_arith_lsr_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Lsr_Imm arm7_enc_arith_lsr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Lsl_Reg arm7_enc_arith_lsl_reg_v -/
theorem arm7_enc_arith_lsl_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Lsl_Reg arm7_enc_arith_lsl_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Lsl_Imm arm7_enc_arith_lsl_imm_v -/
theorem arm7_enc_arith_lsl_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Lsl_Imm arm7_enc_arith_lsl_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_LongMul arm7_enc_arith_longmul_v -/
theorem arm7_enc_arith_longmul_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_LongMul arm7_enc_arith_longmul_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_LongDiv arm7_enc_arith_longdiv_v -/
theorem arm7_enc_arith_longdiv_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))))) arm7_enc_Arith_LongDiv
      arm7_enc_arith_longdiv_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_IMul arm7_enc_arith_imul_v -/
theorem arm7_enc_arith_imul_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_IMul arm7_enc_arith_imul_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_IDiv arm7_enc_arith_idiv_v -/
theorem arm7_enc_arith_idiv_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_IDiv arm7_enc_arith_idiv_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Div arm7_enc_arith_div_v -/
theorem arm7_enc_arith_div_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Div arm7_enc_arith_div_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Asr_Reg arm7_enc_arith_asr_reg_v -/
theorem arm7_enc_arith_asr_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Asr_Reg arm7_enc_arith_asr_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Asr_Imm arm7_enc_arith_asr_imm_v -/
theorem arm7_enc_arith_asr_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Asr_Imm arm7_enc_arith_asr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_And_Reg arm7_enc_arith_and_reg_v -/
theorem arm7_enc_arith_and_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_And_Reg arm7_enc_arith_and_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_And_Imm arm7_enc_arith_and_imm_v -/
theorem arm7_enc_arith_and_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_And_Imm arm7_enc_arith_and_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_AddOverflow arm7_enc_arith_addoverflow_v -/
theorem arm7_enc_arith_addoverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_AddOverflow arm7_enc_arith_addoverflow_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_AddCarry arm7_enc_arith_addcarry_v -/
theorem arm7_enc_arith_addcarry_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm7_enc_Arith_AddCarry arm7_enc_arith_addcarry_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm7_enc_Arith_Add_Reg arm7_enc_arith_add_reg_v -/
theorem arm7_enc_arith_add_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm7_enc_Arith_Add_Reg arm7_enc_arith_add_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm7_enc_Arith_Add_Imm arm7_enc_arith_add_imm_v -/
theorem arm7_enc_arith_add_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm7_enc_Arith_Add_Imm arm7_enc_arith_add_imm_v := by replayed

/- HOL4: ASM_ASM_CONFIG_TYPE arm7_config arm7_config_v -/
theorem arm7_config_v_thm : ASM_ASM_CONFIG_TYPE arm7_config arm7_config_v := by replayed

end arm7Prog
