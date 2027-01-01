import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Compiler.Backend.Serialiser.NumListEncDec
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BackendRecordSizes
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
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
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
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Replay.DecodeProofs7
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace decodeProg
open HOL
open AstProg (ARITH_TYPE DIV_ROUND_TYPE LIT_TYPE OPB_TYPE OP_TYPE PRIM_TYPE_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE THUNK_OP_TYPE WORD_SIZE_TYPE)
open asm (arch_width)
open ast (arith div_round opb prim_type shift test thunk_mode thunk_op word_size)
open backend_common (opw smallnum_op tra)
open backend_enc_dec (asm_arch_width_dec asm_arch_width_dec' ast_arith_dec' ast_div_round_dec' ast_lit_dec' ast_op_dec' ast_opb_dec' ast_prim_type_dec' ast_shift_dec' ast_test_dec' ast_thunk_mode_dec' ast_thunk_op_dec' ast_word_size_dec' backend_common_opw_dec' backend_common_smallnum_op_dec' backend_common_tra_dec' backend_config_dec bvi_exp_dec bvi_exp_dec' bvl_exp_dec bvl_exp_dec' bvl_to_bvi_config_dec closLang_block_op_dec' closLang_const_dec closLang_const_dec' closLang_const_part_dec' closLang_exp_dec closLang_exp_dec' closLang_glob_op_dec' closLang_int_op_dec' closLang_mem_op_dec' closLang_op_dec' closLang_word_op_dec' clos_known_config_dec clos_known_val_approx_dec clos_known_val_approx_dec' clos_to_bvl_config_dec data_to_word_config_dec data_to_word_gc_kind_dec data_to_word_gc_kind_dec' decode_backend_config ffi_ffiname_dec ffi_ffiname_dec' ffi_shmem_op_dec' flat_pattern_config_dec fpSem_fp_bop_dec' fpSem_fp_cmp_dec' fpSem_fp_top_dec' fpSem_fp_uop_dec' lab_to_target_config_dec lab_to_target_shmem_info_num_dec mlstring_dec' presLang_tap_config_dec presLang_tap_config_dec' source_to_flat_config_dec source_to_flat_environment_dec source_to_flat_environment_store_dec source_to_flat_glob_info_dec' source_to_flat_next_indices_dec source_to_flat_var_name_dec source_to_flat_var_name_dec' stack_to_lab_config_dec word8_dec' word_to_stack_config_dec word_to_word_config_dec)
open closLang (block_op const const_part glob_op int_op mem_op word_op)
open clos_known (val_approx)
open data_to_word (gc_kind)
open explorerProg (BACKEND_COMMON_OPW_TYPE BACKEND_COMMON_SMALLNUM_OP_TYPE BACKEND_COMMON_TRA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_BLOCK_OP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_CONST_TYPE CLOSLANG_EXP_TYPE CLOSLANG_GLOB_OP_TYPE CLOSLANG_INT_OP_TYPE CLOSLANG_MEM_OP_TYPE CLOSLANG_OP_TYPE CLOSLANG_WORD_OP_TYPE FPSEM_FP_BOP_TYPE FPSEM_FP_CMP_TYPE FPSEM_FP_TOP_TYPE FPSEM_FP_UOP_TYPE)
open ffi (ffiname shmem_op)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_TO_BVL_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE FFI_FFINAME_TYPE FFI_SHMEM_OP_TYPE FLAT_PATTERN_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE STACK_TO_LAB_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open lab_to_target (shmem_info_num)
open ml_translator (Arrow BOOL CHAR INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open num_list_enc_dec (bool_dec char_dec chars_to_nums chars_to_nums_acc dec_next int_dec list_dec mlstring_dec namespace_dec namespace_dec' namespace_dec'_list num_dec option_dec prod_dec safe_chr safe_chr_list spt_dec spt_dec' spt_dec'' string_dec sum_dec take_pad unit_dec word_dec)
open num_tree_enc_dec (bool_dec' chr_dec' int_dec' list_chr_dec' nth num_dec' num_tree num_tree_dec num_tree_dec' option_dec' pair_dec' word64_dec')
open presLang (tap_config)
open semanticPrimitives (v)
open source_to_flat (environment environment_store glob_info next_indices var_name)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE WORD_TO_WORD_CONFIG_TYPE (LIST_TYPE NUM)) word_to_word_config_dec
    word_to_word_config_dec_v -/
theorem word_to_word_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE WORD_TO_WORD_CONFIG_TYPE (LIST_TYPE NUM)) word_to_word_config_dec
      word_to_word_config_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE WORD_TO_STACK_CONFIG_TYPE (LIST_TYPE NUM)) word_to_stack_config_dec
    word_to_stack_config_dec_v -/
theorem word_to_stack_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE WORD_TO_STACK_CONFIG_TYPE (LIST_TYPE NUM)) word_to_stack_config_dec
      word_to_stack_config_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE WORD (LIST_TYPE NUM)) word_dec word_dec_v_0 -/
theorem word_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE WORD (LIST_TYPE NUM) : word (Fin 64) × List Nat → v → Prop) word_dec word_dec_v_0 := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> WORD8) word8_dec' word8_dec'_v -/
theorem word8_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE WORD word8_dec' word8_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> WORD) word64_dec' word64_dec'_v -/
theorem word64_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE WORD word64_dec' word64_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE UNIT_TYPE (LIST_TYPE NUM)) unit_dec unit_dec_v -/
theorem unit_dec_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE UNIT_TYPE (LIST_TYPE NUM)) unit_dec unit_dec_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)) take_pad take_pad_v -/
theorem take_pad_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM))) take_pad take_pad_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a c) --> (LIST_TYPE NUM --> PAIR_TYPE b c) --> LIST_TYPE NUM -->
   PAIR_TYPE (SUM_TYPE a b) c) sum_dec sum_dec_v -/
theorem sum_dec_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (c : γ → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a c))
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE b c)) (Arrow (LIST_TYPE NUM) (PAIR_TYPE (SUM_TYPE a b) c))) sum_dec
      sum_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE NUM)) string_dec string_dec_v -/
theorem string_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE NUM)) string_dec string_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE STACK_TO_LAB_CONFIG_TYPE (LIST_TYPE NUM)) stack_to_lab_config_dec
    stack_to_lab_config_dec_v -/
theorem stack_to_lab_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE STACK_TO_LAB_CONFIG_TYPE (LIST_TYPE NUM)) stack_to_lab_config_dec
      stack_to_lab_config_dec_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM --> PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM))
    spt_dec spt_dec_v -/
theorem spt_dec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM))) spt_dec spt_dec_v := by replayed

/- HOL4: (NUM --> (LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM)) spt_dec' spt_dec'_v -/
theorem spt_dec'_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
        (Arrow (LIST_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM))))
      spt_dec' spt_dec'_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM --> PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM))
    spt_dec'' spt_dec''_v -/
theorem spt_dec''_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE a) (LIST_TYPE NUM))) spt_dec'' spt_dec''_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> SOURCE_TO_FLAT_VAR_NAME_TYPE) source_to_flat_var_name_dec'
    source_to_flat_var_name_dec'_v -/
theorem source_to_flat_var_name_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE source_to_flat_var_name_dec'
      source_to_flat_var_name_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE (LIST_TYPE NUM)) source_to_flat_next_indices_dec
    source_to_flat_next_indices_dec_v -/
theorem source_to_flat_next_indices_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE (LIST_TYPE NUM)) source_to_flat_next_indices_dec
      source_to_flat_next_indices_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> SOURCE_TO_FLAT_GLOB_INFO_TYPE) source_to_flat_glob_info_dec'
    source_to_flat_glob_info_dec'_v -/
theorem source_to_flat_glob_info_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE source_to_flat_glob_info_dec'
      source_to_flat_glob_info_dec'_v := by replayed

/- HOL4: (NUM --> CHAR) safe_chr safe_chr_v -/
theorem safe_chr_v_thm : Arrow NUM CHAR safe_chr safe_chr_v := by replayed

/- HOL4: (LIST_TYPE NUM --> LIST_TYPE CHAR) safe_chr_list safe_chr_list_v -/
theorem safe_chr_list_v_thm : Arrow (LIST_TYPE NUM) (LIST_TYPE CHAR) safe_chr_list safe_chr_list_v := by replayed

/- HOL4: ((d --> PAIR_TYPE a e) --> (e --> PAIR_TYPE b c) --> d --> PAIR_TYPE (PAIR_TYPE a b) c) prod_dec prod_dec_v -/
theorem prod_dec_v_thm {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (d : δ → v → Prop) (a : α → v → Prop) (e : ε → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow d (PAIR_TYPE a e)) (Arrow (Arrow e (PAIR_TYPE b c)) (Arrow d (PAIR_TYPE (PAIR_TYPE a b) c))) prod_dec
      prod_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> PRESLANG_TAP_CONFIG_TYPE) presLang_tap_config_dec' preslang_tap_config_dec'_v -/
theorem preslang_tap_config_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE PRESLANG_TAP_CONFIG_TYPE presLang_tap_config_dec' preslang_tap_config_dec'_v := by replayed

/- HOL4: ((NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> a) --> (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> b) -->
   NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> PAIR_TYPE a b) pair_dec' pair_dec'_v -/
theorem pair_dec'_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE a)
      (Arrow (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE b) (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE (PAIR_TYPE a b))) pair_dec'
      pair_dec'_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM --> PAIR_TYPE (OPTION_TYPE a) (LIST_TYPE NUM))
    option_dec option_dec_v -/
theorem option_dec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (OPTION_TYPE a) (LIST_TYPE NUM))) option_dec option_dec_v := by replayed

/- HOL4: ((NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> a) --> NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> OPTION_TYPE a) option_dec'
    option_dec'_v -/
theorem option_dec'_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE a) (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE (OPTION_TYPE a)) option_dec'
      option_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE NUM (LIST_TYPE NUM)) num_dec num_dec_v -/
theorem num_dec_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE NUM (LIST_TYPE NUM)) num_dec num_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE NUM (LIST_TYPE NUM)) num_dec num_dec_1_v -/
theorem num_dec_1_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE NUM (LIST_TYPE NUM)) num_dec num_dec_1_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> NUM) num_dec' num_dec'_v -/
theorem num_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE NUM num_dec' num_dec'_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> NUM_TREE_ENC_DEC_NUM_TREE_TYPE) nth nth_2_v -/
theorem nth_2_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) NUM_TREE_ENC_DEC_NUM_TREE_TYPE) nth nth_2_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> NUM_TREE_ENC_DEC_NUM_TREE_TYPE) nth nth_1_v -/
theorem nth_1_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) NUM_TREE_ENC_DEC_NUM_TREE_TYPE) nth nth_1_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)) namespace_dec namespace_dec_v -/
theorem namespace_dec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)))
      namespace_dec namespace_dec_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)) namespace_dec namespace_dec_1_v -/
theorem namespace_dec_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)))
      namespace_dec namespace_dec_1_v := by replayed

/- HOL4: (NUM --> (LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)) namespace_dec' namespace_dec'_v -/
theorem namespace_dec'_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
        (Arrow (LIST_TYPE NUM) (PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM))))
      namespace_dec' namespace_dec'_v := by replayed

/- HOL4: (NUM --> (LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a))) (LIST_TYPE NUM))
    namespace_dec'_list namespace_dec'_list_v -/
theorem namespace_dec'_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
        (Arrow (LIST_TYPE NUM)
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a)))
            (LIST_TYPE NUM))))
      namespace_dec'_list namespace_dec'_list_v := by replayed

/- HOL4: (NUM --> (LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a))) (LIST_TYPE NUM))
    namespace_dec'_list namespace_dec'_list_1_v -/
theorem namespace_dec'_list_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
        (Arrow (LIST_TYPE NUM)
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a)))
            (LIST_TYPE NUM))))
      namespace_dec'_list namespace_dec'_list_1_v := by replayed

/- HOL4: (NUM --> (LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM)) namespace_dec' namespace_dec'_1_v -/
theorem namespace_dec'_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
        (Arrow (LIST_TYPE NUM) (PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE NUM))))
      namespace_dec' namespace_dec'_1_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE STRING_TYPE (LIST_TYPE NUM)) mlstring_dec mlstring_dec_v -/
theorem mlstring_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE STRING_TYPE (LIST_TYPE NUM)) mlstring_dec mlstring_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> STRING_TYPE) mlstring_dec' mlstring_dec'_v -/
theorem mlstring_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE STRING_TYPE mlstring_dec' mlstring_dec'_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE NUM))
    list_dec list_dec_v -/
theorem list_dec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE NUM))) list_dec list_dec_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> PAIR_TYPE a (LIST_TYPE NUM)) --> LIST_TYPE NUM --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE NUM))
    list_dec list_dec_1_v -/
theorem list_dec_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (PAIR_TYPE a (LIST_TYPE NUM)))
      (Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE NUM))) list_dec list_dec_1_v := by replayed

/- HOL4: (NUM --> (b --> PAIR_TYPE a b) --> b --> PAIR_TYPE (LIST_TYPE a) b) list_dec' list_dec'_v -/
theorem list_dec'_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow NUM (Arrow (Arrow b (PAIR_TYPE a b)) (Arrow b (PAIR_TYPE (LIST_TYPE a) b))) num_list_enc_dec.list_dec'
      list_dec'_v := by replayed

/- HOL4: ((NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> a) --> NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> LIST_TYPE a) list_dec' list_dec'_3_v -/
theorem list_dec'_3_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE a) (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE a))
      num_tree_enc_dec.list_dec' list_dec'_3_v := by replayed

/- HOL4: (NUM --> (b --> PAIR_TYPE a b) --> b --> PAIR_TYPE (LIST_TYPE a) b) list_dec' list_dec'_2_v -/
theorem list_dec'_2_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow NUM (Arrow (Arrow b (PAIR_TYPE a b)) (Arrow b (PAIR_TYPE (LIST_TYPE a) b))) num_list_enc_dec.list_dec'
      list_dec'_2_v := by replayed

/- HOL4: ((NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> a) --> NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> LIST_TYPE a) list_dec' list_dec'_1_v -/
theorem list_dec'_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE a) (Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE a))
      num_tree_enc_dec.list_dec' list_dec'_1_v := by replayed

/- HOL4: (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> LIST_TYPE CHAR) list_chr_dec' list_chr_dec'_v -/
theorem list_chr_dec'_v_thm :
    Arrow (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE CHAR) list_chr_dec' list_chr_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE (LIST_TYPE NUM)) lab_to_target_shmem_info_num_dec
    lab_to_target_shmem_info_num_dec_v -/
theorem lab_to_target_shmem_info_num_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE (LIST_TYPE NUM)) lab_to_target_shmem_info_num_dec
      lab_to_target_shmem_info_num_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE INT (LIST_TYPE NUM)) int_dec int_dec_v -/
theorem int_dec_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE INT (LIST_TYPE NUM)) int_dec int_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> INT) int_dec' int_dec'_v -/
theorem int_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE INT int_dec' int_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> INT) int_dec' int_dec'_1_v -/
theorem int_dec'_1_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE INT int_dec' int_dec'_1_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FPSEM_FP_UOP_TYPE) fpSem_fp_uop_dec' fpsem_fp_uop_dec'_v -/
theorem fpsem_fp_uop_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FPSEM_FP_UOP_TYPE fpSem_fp_uop_dec' fpsem_fp_uop_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FPSEM_FP_TOP_TYPE) fpSem_fp_top_dec' fpsem_fp_top_dec'_v -/
theorem fpsem_fp_top_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FPSEM_FP_TOP_TYPE fpSem_fp_top_dec' fpsem_fp_top_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FPSEM_FP_CMP_TYPE) fpSem_fp_cmp_dec' fpsem_fp_cmp_dec'_v -/
theorem fpsem_fp_cmp_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FPSEM_FP_CMP_TYPE fpSem_fp_cmp_dec' fpsem_fp_cmp_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FPSEM_FP_BOP_TYPE) fpSem_fp_bop_dec' fpsem_fp_bop_dec'_v -/
theorem fpsem_fp_bop_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FPSEM_FP_BOP_TYPE fpSem_fp_bop_dec' fpsem_fp_bop_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE FLAT_PATTERN_CONFIG_TYPE (LIST_TYPE NUM)) flat_pattern_config_dec
    flat_pattern_config_dec_v -/
theorem flat_pattern_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE FLAT_PATTERN_CONFIG_TYPE (LIST_TYPE NUM)) flat_pattern_config_dec
      flat_pattern_config_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FFI_SHMEM_OP_TYPE) ffi_shmem_op_dec' ffi_shmem_op_dec'_v -/
theorem ffi_shmem_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FFI_SHMEM_OP_TYPE ffi_shmem_op_dec' ffi_shmem_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> FFI_FFINAME_TYPE) ffi_ffiname_dec' ffi_ffiname_dec'_v -/
theorem ffi_ffiname_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE FFI_FFINAME_TYPE ffi_ffiname_dec' ffi_ffiname_dec'_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE CHAR --> PAIR_TYPE NUM (LIST_TYPE CHAR)) dec_next dec_next_v -/
theorem dec_next_v_thm :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE CHAR) (PAIR_TYPE NUM (LIST_TYPE CHAR)))) dec_next dec_next_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> DATA_TO_WORD_GC_KIND_TYPE) data_to_word_gc_kind_dec' data_to_word_gc_kind_dec'_v -/
theorem data_to_word_gc_kind_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE DATA_TO_WORD_GC_KIND_TYPE data_to_word_gc_kind_dec' data_to_word_gc_kind_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_WORD_OP_TYPE) closLang_word_op_dec' closlang_word_op_dec'_v -/
theorem closlang_word_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_WORD_OP_TYPE closLang_word_op_dec' closlang_word_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_OP_TYPE) closLang_op_dec' closlang_op_dec'_v -/
theorem closlang_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_OP_TYPE closLang_op_dec' closlang_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_MEM_OP_TYPE) closLang_mem_op_dec' closlang_mem_op_dec'_v -/
theorem closlang_mem_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_MEM_OP_TYPE closLang_mem_op_dec' closlang_mem_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_INT_OP_TYPE) closLang_int_op_dec' closlang_int_op_dec'_v -/
theorem closlang_int_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_INT_OP_TYPE closLang_int_op_dec' closlang_int_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_GLOB_OP_TYPE) closLang_glob_op_dec' closlang_glob_op_dec'_v -/
theorem closlang_glob_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_GLOB_OP_TYPE closLang_glob_op_dec' closlang_glob_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_EXP_TYPE) closLang_exp_dec' closlang_exp_dec'_v -/
theorem closlang_exp_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_EXP_TYPE closLang_exp_dec' closlang_exp_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_CONST_PART_TYPE) closLang_const_part_dec' closlang_const_part_dec'_v -/
theorem closlang_const_part_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_CONST_PART_TYPE closLang_const_part_dec' closlang_const_part_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_CONST_TYPE) closLang_const_dec' closlang_const_dec'_v -/
theorem closlang_const_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_CONST_TYPE closLang_const_dec' closlang_const_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOSLANG_BLOCK_OP_TYPE) closLang_block_op_dec' closlang_block_op_dec'_v -/
theorem closlang_block_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOSLANG_BLOCK_OP_TYPE closLang_block_op_dec' closlang_block_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE) clos_known_val_approx_dec'
    clos_known_val_approx_dec'_v -/
theorem clos_known_val_approx_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CLOS_KNOWN_VAL_APPROX_TYPE clos_known_val_approx_dec'
      clos_known_val_approx_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CHAR) chr_dec' chr_dec'_v -/
theorem chr_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CHAR chr_dec' chr_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> CHAR) chr_dec' chr_dec'_1_v -/
theorem chr_dec'_1_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE CHAR chr_dec' chr_dec'_1_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE NUM) chars_to_nums chars_to_nums_v -/
theorem chars_to_nums_v_thm : Arrow (LIST_TYPE CHAR) (LIST_TYPE NUM) chars_to_nums chars_to_nums_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE NUM --> LIST_TYPE NUM) chars_to_nums_acc chars_to_nums_acc_v -/
theorem chars_to_nums_acc_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) chars_to_nums_acc chars_to_nums_acc_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CHAR (LIST_TYPE NUM)) char_dec char_dec_v -/
theorem char_dec_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE CHAR (LIST_TYPE NUM)) char_dec char_dec_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CHAR (LIST_TYPE NUM)) char_dec char_dec_1_v -/
theorem char_dec_1_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE CHAR (LIST_TYPE NUM)) char_dec char_dec_1_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BVL_EXP_TYPE) bvl_exp_dec' bvl_exp_dec'_v -/
theorem bvl_exp_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BVL_EXP_TYPE bvl_exp_dec' bvl_exp_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BVI_EXP_TYPE) bvi_exp_dec' bvi_exp_dec'_v -/
theorem bvi_exp_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BVI_EXP_TYPE bvi_exp_dec' bvi_exp_dec'_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE BOOL (LIST_TYPE NUM)) bool_dec bool_dec_v -/
theorem bool_dec_v_thm : Arrow (LIST_TYPE NUM) (PAIR_TYPE BOOL (LIST_TYPE NUM)) bool_dec bool_dec_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BOOL) bool_dec' bool_dec'_v -/
theorem bool_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BOOL bool_dec' bool_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BACKEND_COMMON_TRA_TYPE) backend_common_tra_dec' backend_common_tra_dec'_v -/
theorem backend_common_tra_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BACKEND_COMMON_TRA_TYPE backend_common_tra_dec' backend_common_tra_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BACKEND_COMMON_SMALLNUM_OP_TYPE) backend_common_smallnum_op_dec'
    backend_common_smallnum_op_dec'_v -/
theorem backend_common_smallnum_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BACKEND_COMMON_SMALLNUM_OP_TYPE backend_common_smallnum_op_dec'
      backend_common_smallnum_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> BACKEND_COMMON_OPW_TYPE) backend_common_opw_dec' backend_common_opw_dec'_v -/
theorem backend_common_opw_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE BACKEND_COMMON_OPW_TYPE backend_common_opw_dec' backend_common_opw_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> WORD_SIZE_TYPE) ast_word_size_dec' ast_word_size_dec'_v -/
theorem ast_word_size_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE WORD_SIZE_TYPE ast_word_size_dec' ast_word_size_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> THUNK_OP_TYPE) ast_thunk_op_dec' ast_thunk_op_dec'_v -/
theorem ast_thunk_op_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE THUNK_OP_TYPE ast_thunk_op_dec' ast_thunk_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> THUNK_MODE_TYPE) ast_thunk_mode_dec' ast_thunk_mode_dec'_v -/
theorem ast_thunk_mode_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE THUNK_MODE_TYPE ast_thunk_mode_dec' ast_thunk_mode_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> TEST_TYPE) ast_test_dec' ast_test_dec'_v -/
theorem ast_test_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE TEST_TYPE ast_test_dec' ast_test_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> SHIFT_TYPE) ast_shift_dec' ast_shift_dec'_v -/
theorem ast_shift_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE SHIFT_TYPE ast_shift_dec' ast_shift_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> PRIM_TYPE_TYPE) ast_prim_type_dec' ast_prim_type_dec'_v -/
theorem ast_prim_type_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE PRIM_TYPE_TYPE ast_prim_type_dec' ast_prim_type_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> OPB_TYPE) ast_opb_dec' ast_opb_dec'_v -/
theorem ast_opb_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE OPB_TYPE ast_opb_dec' ast_opb_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> OP_TYPE) ast_op_dec' ast_op_dec'_v -/
theorem ast_op_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE OP_TYPE ast_op_dec' ast_op_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> LIT_TYPE) ast_lit_dec' ast_lit_dec'_v -/
theorem ast_lit_dec'_v_thm : Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE LIT_TYPE ast_lit_dec' ast_lit_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> DIV_ROUND_TYPE) ast_div_round_dec' ast_div_round_dec'_v -/
theorem ast_div_round_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE DIV_ROUND_TYPE ast_div_round_dec' ast_div_round_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> ARITH_TYPE) ast_arith_dec' ast_arith_dec'_v -/
theorem ast_arith_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE ARITH_TYPE ast_arith_dec' ast_arith_dec'_v := by replayed

/- HOL4: (NUM_TREE_ENC_DEC_NUM_TREE_TYPE --> ASM_ARCH_WIDTH_TYPE) asm_arch_width_dec' asm_arch_width_dec'_v -/
theorem asm_arch_width_dec'_v_thm :
    Arrow NUM_TREE_ENC_DEC_NUM_TREE_TYPE ASM_ARCH_WIDTH_TYPE asm_arch_width_dec' asm_arch_width_dec'_v := by replayed

end decodeProg
