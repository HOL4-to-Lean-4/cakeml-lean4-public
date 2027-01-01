import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Misc.Misc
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
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog3
import CakeML.Replay.Arm8BProofs0
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace arm8Prog
open HOL
open AstProg (SHIFT_TYPE)
open ag32Prog (ASM_ASM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE)
open arm8 (DecodeBitMasks EncodeBitMask EncodeBitMaskAux ShiftType ShiftType2num)
open arm8_target (arm8_enc arm8_shv arm8_valid_imm log2 valid_immediate)
open asm (asm binop cmp)
open ast (shift)
open misc (any_word64_ror)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE PRECONDITION WORD)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (WORD --> WORD --> BOOL) $<= word_le_1_v -/
theorem word_le_1_v_thm :
    Arrow (WORD : word (Fin 64) → v → Prop) (Arrow WORD BOOL : (word (Fin 64) → Prop) → v → Prop) word_le word_le_1_v := by replayed

/- HOL4: (WORD --> LIST_TYPE BOOL) w2v w2v_v -/
theorem w2v_v_thm : Arrow (WORD : word (Fin 6) → v → Prop) (LIST_TYPE BOOL) w2v w2v_v := by replayed

/- HOL4: (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> WORD --> BOOL) valid_immediate valid_immediate_1_v -/
theorem valid_immediate_1_v_thm :
    Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow WORD BOOL) valid_immediate valid_immediate_1_v := by replayed

/- HOL4: (ARM8_SHIFTTYPE_TYPE --> NUM) ShiftType2num shifttype2num_v -/
theorem shifttype2num_v_thm : Arrow ARM8_SHIFTTYPE_TYPE NUM ShiftType2num shifttype2num_v := by replayed

/- HOL4:  [.] (Eq (LIST_TYPE BOOL) v4 --> Eq NUM v3 --> LIST_TYPE BOOL) rotate rotate_v -/
theorem rotate_v_thm (v4 : List Prop) (v3 : Nat) :
    PRECONDITION (rotate_side v4 v3) →
      Arrow (ml_translator.Eq (LIST_TYPE BOOL) v4) (Arrow (ml_translator.Eq NUM v3) (LIST_TYPE BOOL)) rotate rotate_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM --> LIST_TYPE BOOL) replicate replicate_v -/
theorem replicate_v_thm : Arrow (LIST_TYPE BOOL) (Arrow NUM (LIST_TYPE BOOL)) replicate replicate_v := by replayed

/- HOL4: (NUM --> NUM) log2 log2_v -/
theorem log2_v_thm : Arrow NUM NUM log2 log2_v := by replayed

/- HOL4: (WORD --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) EncodeBitMaskAux encodebitmaskaux_v -/
theorem encodebitmaskaux_v_thm :
    Arrow (WORD : word (Fin 64) → v → Prop) (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) EncodeBitMaskAux encodebitmaskaux_v := by replayed

/- HOL4: (WORD --> OPTION_TYPE (PAIR_TYPE WORD (PAIR_TYPE WORD WORD))) EncodeBitMask encodebitmask_v -/
theorem encodebitmask_v_thm :
    Arrow (WORD : word (Fin 64) → v → Prop)
      (OPTION_TYPE (PAIR_TYPE WORD (PAIR_TYPE WORD WORD)) :
        Option (word (Fin 1) × word (Fin 6) × word (Fin 6)) → v → Prop)
      EncodeBitMask encodebitmask_v := by replayed

/- HOL4: (PAIR_TYPE WORD (PAIR_TYPE WORD (PAIR_TYPE WORD BOOL)) --> OPTION_TYPE (PAIR_TYPE WORD WORD)) DecodeBitMasks
    decodebitmasks_v -/
theorem decodebitmasks_v_thm :
    Arrow
      (PAIR_TYPE WORD (PAIR_TYPE WORD (PAIR_TYPE WORD BOOL)) :
        word (Fin 1) × word (Fin 6) × word (Fin 6) × Prop → v → Prop)
      (OPTION_TYPE (PAIR_TYPE WORD WORD) : Option (word (Fin 64) × word (Fin 64)) → v → Prop) DecodeBitMasks
      decodebitmasks_v := by replayed

/- HOL4: (BOOL --> WORD --> NUM) ct_curr ct_curr_v -/
theorem ct_curr_v_thm : Arrow BOOL (Arrow WORD NUM) ct_curr ct_curr_v := by replayed

/- HOL4: (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) arm8_valid_imm arm8_valid_imm_v -/
theorem arm8_valid_imm_v_thm :
    Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL) arm8_valid_imm arm8_valid_imm_v := by replayed

/- HOL4: (SHIFT_TYPE --> ARM8_SHIFTTYPE_TYPE) arm8_shv arm8_shv_v -/
theorem arm8_shv_v_thm : Arrow SHIFT_TYPE ARM8_SHIFTTYPE_TYPE arm8_shv arm8_shv_v := by replayed

/- HOL4: (ASM_ASM_TYPE --> LIST_TYPE WORD8) arm8_enc arm8_enc_v -/
theorem arm8_enc_v_thm : Arrow ASM_ASM_TYPE (LIST_TYPE WORD) arm8_enc arm8_enc_v := by replayed

/- HOL4: LIST_TYPE WORD8 arm8_enc_Skip arm8_enc_skip_v -/
theorem arm8_enc_skip_v_thm : LIST_TYPE WORD arm8_enc_Skip arm8_enc_skip_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Store arm8_enc_mem_store_v -/
theorem arm8_enc_mem_store_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Store arm8_enc_mem_store_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Store8 arm8_enc_mem_store8_v -/
theorem arm8_enc_mem_store8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Store8 arm8_enc_mem_store8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Store32 arm8_enc_mem_store32_v -/
theorem arm8_enc_mem_store32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Store32 arm8_enc_mem_store32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Store16 arm8_enc_mem_store16_v -/
theorem arm8_enc_mem_store16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Store16 arm8_enc_mem_store16_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Load arm8_enc_mem_load_v -/
theorem arm8_enc_mem_load_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Load arm8_enc_mem_load_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Load8 arm8_enc_mem_load8_v -/
theorem arm8_enc_mem_load8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Load8 arm8_enc_mem_load8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Load32 arm8_enc_mem_load32_v -/
theorem arm8_enc_mem_load32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Load32 arm8_enc_mem_load32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Mem_Load16 arm8_enc_mem_load16_v -/
theorem arm8_enc_mem_load16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Mem_Load16 arm8_enc_mem_load16_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Loc arm8_enc_loc_v -/
theorem arm8_enc_loc_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) arm8_enc_Loc arm8_enc_loc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8) arm8_enc_JumpReg arm8_enc_jumpreg_v -/
theorem arm8_enc_jumpreg_v_thm : Arrow NUM (LIST_TYPE WORD) arm8_enc_JumpReg arm8_enc_jumpreg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Test_Reg arm8_enc_jumpcmp_test_reg_v -/
theorem arm8_enc_jumpcmp_test_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Test_Reg arm8_enc_jumpcmp_test_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Test_Imm arm8_enc_jumpcmp_test_imm_v -/
theorem arm8_enc_jumpcmp_test_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Test_Imm arm8_enc_jumpcmp_test_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotTest_Reg arm8_enc_jumpcmp_nottest_reg_v -/
theorem arm8_enc_jumpcmp_nottest_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotTest_Reg arm8_enc_jumpcmp_nottest_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotTest_Imm arm8_enc_jumpcmp_nottest_imm_v -/
theorem arm8_enc_jumpcmp_nottest_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotTest_Imm arm8_enc_jumpcmp_nottest_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotLower_Reg arm8_enc_jumpcmp_notlower_reg_v -/
theorem arm8_enc_jumpcmp_notlower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotLower_Reg arm8_enc_jumpcmp_notlower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotLower_Imm arm8_enc_jumpcmp_notlower_imm_v -/
theorem arm8_enc_jumpcmp_notlower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotLower_Imm arm8_enc_jumpcmp_notlower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotLess_Reg arm8_enc_jumpcmp_notless_reg_v -/
theorem arm8_enc_jumpcmp_notless_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotLess_Reg arm8_enc_jumpcmp_notless_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotLess_Imm arm8_enc_jumpcmp_notless_imm_v -/
theorem arm8_enc_jumpcmp_notless_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotLess_Imm arm8_enc_jumpcmp_notless_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotEqual_Reg arm8_enc_jumpcmp_notequal_reg_v -/
theorem arm8_enc_jumpcmp_notequal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotEqual_Reg arm8_enc_jumpcmp_notequal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_NotEqual_Imm arm8_enc_jumpcmp_notequal_imm_v -/
theorem arm8_enc_jumpcmp_notequal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_NotEqual_Imm arm8_enc_jumpcmp_notequal_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Lower_Reg arm8_enc_jumpcmp_lower_reg_v -/
theorem arm8_enc_jumpcmp_lower_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Lower_Reg arm8_enc_jumpcmp_lower_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Lower_Imm arm8_enc_jumpcmp_lower_imm_v -/
theorem arm8_enc_jumpcmp_lower_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Lower_Imm arm8_enc_jumpcmp_lower_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Less_Reg arm8_enc_jumpcmp_less_reg_v -/
theorem arm8_enc_jumpcmp_less_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Less_Reg arm8_enc_jumpcmp_less_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Less_Imm arm8_enc_jumpcmp_less_imm_v -/
theorem arm8_enc_jumpcmp_less_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Less_Imm arm8_enc_jumpcmp_less_imm_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Equal_Reg arm8_enc_jumpcmp_equal_reg_v -/
theorem arm8_enc_jumpcmp_equal_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Equal_Reg arm8_enc_jumpcmp_equal_reg_v := by replayed

/- HOL4: (NUM --> INT --> INT --> LIST_TYPE WORD8) arm8_enc_JumpCmp_Equal_Imm arm8_enc_jumpcmp_equal_imm_v -/
theorem arm8_enc_jumpcmp_equal_imm_v_thm :
    Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD))) arm8_enc_JumpCmp_Equal_Imm arm8_enc_jumpcmp_equal_imm_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) arm8_enc_Jump arm8_enc_jump_v -/
theorem arm8_enc_jump_v_thm : Arrow INT (LIST_TYPE WORD) arm8_enc_Jump arm8_enc_jump_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Const arm8_enc_const_v -/
theorem arm8_enc_const_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) arm8_enc_Const arm8_enc_const_v := by replayed

/- HOL4: (INT --> LIST_TYPE WORD8) arm8_enc_Call arm8_enc_call_v -/
theorem arm8_enc_call_v_thm : Arrow INT (LIST_TYPE WORD) arm8_enc_Call arm8_enc_call_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Xor_Reg arm8_enc_arith_xor_reg_v -/
theorem arm8_enc_arith_xor_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Xor_Reg arm8_enc_arith_xor_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Xor_Imm arm8_enc_arith_xor_imm_v -/
theorem arm8_enc_arith_xor_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Xor_Imm arm8_enc_arith_xor_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_SubOverflow arm8_enc_arith_suboverflow_v -/
theorem arm8_enc_arith_suboverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm8_enc_Arith_SubOverflow arm8_enc_arith_suboverflow_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Sub_Reg arm8_enc_arith_sub_reg_v -/
theorem arm8_enc_arith_sub_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Sub_Reg arm8_enc_arith_sub_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Sub_Imm arm8_enc_arith_sub_imm_v -/
theorem arm8_enc_arith_sub_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Sub_Imm arm8_enc_arith_sub_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Ror_Reg arm8_enc_arith_ror_reg_v -/
theorem arm8_enc_arith_ror_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Ror_Reg arm8_enc_arith_ror_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Ror_Imm arm8_enc_arith_ror_imm_v -/
theorem arm8_enc_arith_ror_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Ror_Imm arm8_enc_arith_ror_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Or_Reg arm8_enc_arith_or_reg_v -/
theorem arm8_enc_arith_or_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Or_Reg arm8_enc_arith_or_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Or_Imm arm8_enc_arith_or_imm_v -/
theorem arm8_enc_arith_or_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Or_Imm arm8_enc_arith_or_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Lsr_Reg arm8_enc_arith_lsr_reg_v -/
theorem arm8_enc_arith_lsr_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Lsr_Reg arm8_enc_arith_lsr_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Lsr_Imm arm8_enc_arith_lsr_imm_v -/
theorem arm8_enc_arith_lsr_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Lsr_Imm arm8_enc_arith_lsr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Lsl_Reg arm8_enc_arith_lsl_reg_v -/
theorem arm8_enc_arith_lsl_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Lsl_Reg arm8_enc_arith_lsl_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Lsl_Imm arm8_enc_arith_lsl_imm_v -/
theorem arm8_enc_arith_lsl_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Lsl_Imm arm8_enc_arith_lsl_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_LongMul arm8_enc_arith_longmul_v -/
theorem arm8_enc_arith_longmul_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm8_enc_Arith_LongMul arm8_enc_arith_longmul_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_LongDiv arm8_enc_arith_longdiv_v -/
theorem arm8_enc_arith_longdiv_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))))) arm8_enc_Arith_LongDiv
      arm8_enc_arith_longdiv_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Div arm8_enc_arith_div_v -/
theorem arm8_enc_arith_div_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Div arm8_enc_arith_div_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Asr_Reg arm8_enc_arith_asr_reg_v -/
theorem arm8_enc_arith_asr_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Asr_Reg arm8_enc_arith_asr_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Asr_Imm arm8_enc_arith_asr_imm_v -/
theorem arm8_enc_arith_asr_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Asr_Imm arm8_enc_arith_asr_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_And_Reg arm8_enc_arith_and_reg_v -/
theorem arm8_enc_arith_and_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_And_Reg arm8_enc_arith_and_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_And_Imm arm8_enc_arith_and_imm_v -/
theorem arm8_enc_arith_and_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_And_Imm arm8_enc_arith_and_imm_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_AddOverflow arm8_enc_arith_addoverflow_v -/
theorem arm8_enc_arith_addoverflow_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm8_enc_Arith_AddOverflow arm8_enc_arith_addoverflow_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_AddCarry arm8_enc_arith_addcarry_v -/
theorem arm8_enc_arith_addcarry_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD)))) arm8_enc_Arith_AddCarry arm8_enc_arith_addcarry_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE WORD8) arm8_enc_Arith_Add_Reg arm8_enc_arith_add_reg_v -/
theorem arm8_enc_arith_add_reg_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (LIST_TYPE WORD))) arm8_enc_Arith_Add_Reg arm8_enc_arith_add_reg_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) arm8_enc_Arith_Add_Imm arm8_enc_arith_add_imm_v -/
theorem arm8_enc_arith_add_imm_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) arm8_enc_Arith_Add_Imm arm8_enc_arith_add_imm_v := by replayed

/- HOL4: (WORD --> NUM --> WORD) any_word64_ror any_word64_ror_v -/
theorem any_word64_ror_v_thm : Arrow WORD (Arrow NUM WORD) any_word64_ror any_word64_ror_v := by replayed

/- HOL4: ASM_ASM_CONFIG_TYPE arm8_config arm8_config_v -/
theorem arm8_config_v_thm : ag32Prog.ASM_ASM_CONFIG_TYPE arm8_target.arm8_config arm8_config_v := by replayed

end arm8Prog
