import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfFFITypeExtras
import CakeML.Characteristic.CfHeapsBase
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.LabFilter
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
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
import CakeML.Prelude.InferenceSizes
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
import CakeML.Prelude.SetSep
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
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Replay.FromLabProofs11
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_labProg
open HOL
open AstProg (SHIFT_TYPE)
open ag32Prog (ASM_ADDR_TYPE ASM_ARCHITECTURE_TYPE ASM_ARITH_TYPE ASM_ASM_CONFIG_TYPE ASM_ASM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE ASM_FP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open asm (addr arch_bytes arch_shift arch_width arch_width_bits arch_wordsize architecture arith arith_ok asm asm_config asm_ok binop cmp cmp_ok fp fp_ok fp_reg_ok inst inst_ok int_offset_ok memop offset_ok reg_imm reg_imm_ok reg_ok)
open ast (Alength App Asub Aupdate Con Handle Ident Pcon Pvar Raise op pat shift)
open backend (attach_bitmaps from_lab)
open cfFFIType (ffi)
open cfHeapsBase (ffi_result heap_part)
open clos_known (val_approx)
open data_to_word (gc_kind)
open displayLang (sExp)
open explorerProg (BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE)
open ffi (ffiname shmem_op)
open hol_baseProg (SPTREE_SPT_TYPE)
open labLang (asm_or_shmem asm_with_lab lab line sec)
open lab_filter (filter_skip not_skip)
open lab_to_target (add_nop compile compile_lab compile_shmem compute_labels_alt enc_lines_again enc_secs_again ffi_offset find_ffi_names find_pos get_ffi_index get_jump_offset get_label get_memop_info get_shmem_info get_symbols get_zero_labs_acc lab_inst line_bytes line_get_zero_labs_acc line_ok_light lines_upd_lab_len list_add_if_fresh pad_bytes pad_code pad_section prog_to_bytes remove_labels_loop sec_get_zero_labs_acc sec_length sec_ok_light section_labels shmem_info_num upd_lab_len zero_labs_acc_exist zero_labs_acc_of)
open misc (find_index list_subset)
open ml_monadBase (M_failure exc)
open ml_monad_translator (EvalM MONAD write_list)
open ml_monad_translatorBase (ARRAY_REL)
open ml_prog (lookup_cons)
open ml_translator (Arrow BOOL CHAR CONTAINER Eval INT LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE WORD)
open mlstring (implode mlstring)
open monadic_enc (hash_arith hash_asm hash_binop hash_cmp hash_fp hash_inst hash_memop hash_reg_imm hash_shift)
open monadic_enc64 (enc_secs_64 enc_secs_64_aux enc_state_64 handle_Fail handle_Subscript hash_tab_64_length hash_tab_64_sub ienc_state_64 raise_Fail raise_Subscript state_exn_64 update_hash_tab_64)
open presLang (asm_addr_to_display asm_arith_to_display asm_asm_to_display asm_binop_to_display asm_cmp_to_display asm_fp_to_display asm_inst_to_display asm_memop_to_display asm_reg_imm_to_display item_with_word lab_asm_to_display lab_fun_to_display lab_line_to_display num_to_hex tap_config word_to_display)
open semanticPrimitives (ExnStamp result sem_env stamp v)
open set_sep (STAR emp)
open source_to_flat (environment environment_store next_indices var_name)
open sptree (foldi lrnext toAList)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (WORD_TO_WORD_CONFIG_TYPE --> NUM) config_reg_alg word_to_word_recordtypeconfigseldefreg_alg_v -/
theorem word_to_word_recordtypeconfigseldefreg_alg_v_thm :
    Arrow WORD_TO_WORD_CONFIG_TYPE NUM word_to_word.recordtype.config.seldef.reg_alg
      word_to_word_recordtypeconfigseldefreg_alg_v := by replayed

/- HOL4: ((NUM --> NUM) --> WORD_TO_WORD_CONFIG_TYPE --> WORD_TO_WORD_CONFIG_TYPE) reg_alg_fupd
    word_to_word_recordtypeconfigseldefreg_alg_fupd_v -/
theorem word_to_word_recordtypeconfigseldefreg_alg_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow WORD_TO_WORD_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
      word_to_word.recordtype.config.seldef.reg_alg_fupd word_to_word_recordtypeconfigseldefreg_alg_fupd_v := by replayed

/- HOL4: (WORD_TO_WORD_CONFIG_TYPE --> LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) config_col_oracle
    word_to_word_recordtypeconfigseldefcol_oracle_v -/
theorem word_to_word_recordtypeconfigseldefcol_oracle_v_thm :
    Arrow WORD_TO_WORD_CONFIG_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
      word_to_word.recordtype.config.seldef.col_oracle word_to_word_recordtypeconfigseldefcol_oracle_v := by replayed

/- HOL4: ((LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) --> LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) -->
   WORD_TO_WORD_CONFIG_TYPE --> WORD_TO_WORD_CONFIG_TYPE) col_oracle_fupd
    word_to_word_recordtypeconfigseldefcol_oracle_fupd_v -/
theorem word_to_word_recordtypeconfigseldefcol_oracle_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))))
      (Arrow WORD_TO_WORD_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE) word_to_word.recordtype.config.seldef.col_oracle_fupd
      word_to_word_recordtypeconfigseldefcol_oracle_fupd_v := by replayed

/- HOL4: (WORD_TO_STACK_CONFIG_TYPE --> SPTREE_SPT_TYPE NUM) config_stack_frame_size
    word_to_stack_recordtypeconfigseldefstack_frame_size_v -/
theorem word_to_stack_recordtypeconfigseldefstack_frame_size_v_thm :
    Arrow WORD_TO_STACK_CONFIG_TYPE (SPTREE_SPT_TYPE NUM) word_to_stack.config.stack_frame_size
      word_to_stack_recordtypeconfigseldefstack_frame_size_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> WORD_TO_STACK_CONFIG_TYPE --> WORD_TO_STACK_CONFIG_TYPE)
    stack_frame_size_fupd word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v -/
theorem word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow WORD_TO_STACK_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE)
      (fun x x_1 => { x_1 with stack_frame_size := x (word_to_stack.config.stack_frame_size x_1) })
      word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v := by replayed

/- HOL4: (WORD_TO_STACK_CONFIG_TYPE --> NUM) config_bitmaps_length word_to_stack_recordtypeconfigseldefbitmaps_length_v -/
theorem word_to_stack_recordtypeconfigseldefbitmaps_length_v_thm :
    Arrow WORD_TO_STACK_CONFIG_TYPE NUM word_to_stack.config.bitmaps_length
      word_to_stack_recordtypeconfigseldefbitmaps_length_v := by replayed

/- HOL4: ((NUM --> NUM) --> WORD_TO_STACK_CONFIG_TYPE --> WORD_TO_STACK_CONFIG_TYPE) bitmaps_length_fupd
    word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v -/
theorem word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow WORD_TO_STACK_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE)
      (fun x x_1 => { x_1 with bitmaps_length := x (word_to_stack.config.bitmaps_length x_1) })
      word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v := by replayed

/- HOL4: (STACK_TO_LAB_CONFIG_TYPE --> SPTREE_SPT_TYPE NUM) config_reg_names stack_to_lab_recordtypeconfigseldefreg_names_v -/
theorem stack_to_lab_recordtypeconfigseldefreg_names_v_thm :
    Arrow STACK_TO_LAB_CONFIG_TYPE (SPTREE_SPT_TYPE NUM) stack_to_lab.recordtype.config.seldef.reg_names
      stack_to_lab_recordtypeconfigseldefreg_names_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> STACK_TO_LAB_CONFIG_TYPE --> STACK_TO_LAB_CONFIG_TYPE)
    reg_names_fupd stack_to_lab_recordtypeconfigseldefreg_names_fupd_v -/
theorem stack_to_lab_recordtypeconfigseldefreg_names_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow STACK_TO_LAB_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE)
      stack_to_lab.recordtype.config.seldef.reg_names_fupd stack_to_lab_recordtypeconfigseldefreg_names_fupd_v := by replayed

/- HOL4: (STACK_TO_LAB_CONFIG_TYPE --> BOOL) config_perf_calls stack_to_lab_recordtypeconfigseldefperf_calls_v -/
theorem stack_to_lab_recordtypeconfigseldefperf_calls_v_thm :
    Arrow STACK_TO_LAB_CONFIG_TYPE BOOL stack_to_lab.recordtype.config.seldef.perf_calls
      stack_to_lab_recordtypeconfigseldefperf_calls_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> STACK_TO_LAB_CONFIG_TYPE --> STACK_TO_LAB_CONFIG_TYPE) perf_calls_fupd
    stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v -/
theorem stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow STACK_TO_LAB_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE)
      stack_to_lab.recordtype.config.seldef.perf_calls_fupd stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v := by replayed

/- HOL4: (STACK_TO_LAB_CONFIG_TYPE --> BOOL) config_jump stack_to_lab_recordtypeconfigseldefjump_v -/
theorem stack_to_lab_recordtypeconfigseldefjump_v_thm :
    Arrow STACK_TO_LAB_CONFIG_TYPE BOOL stack_to_lab.recordtype.config.seldef.jump
      stack_to_lab_recordtypeconfigseldefjump_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> STACK_TO_LAB_CONFIG_TYPE --> STACK_TO_LAB_CONFIG_TYPE) jump_fupd
    stack_to_lab_recordtypeconfigseldefjump_fupd_v -/
theorem stack_to_lab_recordtypeconfigseldefjump_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow STACK_TO_LAB_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE)
      stack_to_lab.recordtype.config.seldef.jump_fupd stack_to_lab_recordtypeconfigseldefjump_fupd_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) toAList sptree_toalist_v -/
theorem sptree_toalist_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) toAList sptree_toalist_v := by replayed

/- HOL4: (NUM --> NUM) sptree$lrnext sptree_lrnext_v -/
theorem sptree_lrnext_v_thm : Arrow NUM NUM lrnext sptree_lrnext_v := by replayed

/- HOL4: ((NUM --> UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE) --> LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE) --> SPTREE_SPT_TYPE UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) foldi
    sptree_foldi_v -/
theorem sptree_foldi_v_thm :
    Arrow
      (Arrow NUM (Arrow UNIT_TYPE (Arrow (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)))))
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE))
          (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)))))
      foldi sptree_foldi_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> NUM) next_indices_vidx source_to_flat_recordtypenext_indicesseldefvidx_v -/
theorem source_to_flat_recordtypenext_indicesseldefvidx_v_thm :
    Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE NUM next_indices.vidx source_to_flat_recordtypenext_indicesseldefvidx_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE) vidx_fupd
    source_to_flat_recordtypenext_indicesseldefvidx_fupd_v -/
theorem source_to_flat_recordtypenext_indicesseldefvidx_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE)
      (fun x x_1 => { x_1 with vidx := x (next_indices.vidx x_1) }) source_to_flat_recordtypenext_indicesseldefvidx_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> NUM) next_indices_tidx source_to_flat_recordtypenext_indicesseldeftidx_v -/
theorem source_to_flat_recordtypenext_indicesseldeftidx_v_thm :
    Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE NUM next_indices.tidx source_to_flat_recordtypenext_indicesseldeftidx_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE) tidx_fupd
    source_to_flat_recordtypenext_indicesseldeftidx_fupd_v -/
theorem source_to_flat_recordtypenext_indicesseldeftidx_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE)
      (fun x x_1 => { x_1 with tidx := x (next_indices.tidx x_1) }) source_to_flat_recordtypenext_indicesseldeftidx_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> NUM) next_indices_eidx source_to_flat_recordtypenext_indicesseldefeidx_v -/
theorem source_to_flat_recordtypenext_indicesseldefeidx_v_thm :
    Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE NUM next_indices.eidx source_to_flat_recordtypenext_indicesseldefeidx_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE) eidx_fupd
    source_to_flat_recordtypenext_indicesseldefeidx_fupd_v -/
theorem source_to_flat_recordtypenext_indicesseldefeidx_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE)
      (fun x x_1 => { x_1 with eidx := x (next_indices.eidx x_1) }) source_to_flat_recordtypenext_indicesseldefeidx_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE)
    environment_v source_to_flat_recordtypeenvironmentseldefv_v -/
theorem source_to_flat_recordtypeenvironmentseldefv_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE)
      environment.v source_to_flat_recordtypeenvironmentseldefv_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE) -->
   SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) v_fupd
    source_to_flat_recordtypeenvironmentseldefv_fupd_v -/
theorem source_to_flat_recordtypeenvironmentseldefv_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE)
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE))
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
      (fun x x_1 => { x_1 with v := x (environment.v x_1) }) source_to_flat_recordtypeenvironmentseldefv_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
     (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM)))))) environment_c
    source_to_flat_recordtypeenvironmentseldefc_v -/
theorem source_to_flat_recordtypeenvironmentseldefc_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
        (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))))
      environment.c source_to_flat_recordtypeenvironmentseldefc_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
      (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
      (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM)))))) -->
   SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) c_fupd
    source_to_flat_recordtypeenvironmentseldefc_fupd_v -/
theorem source_to_flat_recordtypeenvironmentseldefc_fupd_v_thm :
    Arrow
      (Arrow
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM)))))))
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
      (fun x x_1 => { x_1 with c := x (environment.c x_1) }) source_to_flat_recordtypeenvironmentseldefc_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE --> NUM) environment_store_next
    source_to_flat_recordtypeenvironment_storeseldefnext_v -/
theorem source_to_flat_recordtypeenvironment_storeseldefnext_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE NUM environment_store.next
      source_to_flat_recordtypeenvironment_storeseldefnext_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE) next_fupd
    source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v -/
theorem source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE)
      (fun x x_1 => { x_1 with next := x (environment_store.next x_1) })
      source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE))
    environment_store_env_gens source_to_flat_recordtypeenvironment_storeseldefenv_gens_v -/
theorem source_to_flat_recordtypeenvironment_storeseldefenv_gens_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE))
      environment_store.env_gens source_to_flat_recordtypeenvironment_storeseldefenv_gens_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) -->
    SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)) --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE -->
   SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE) env_gens_fupd source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v -/
theorem source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v_thm :
    Arrow
      (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE))
        (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)))
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE)
      (fun x x_1 => { x_1 with env_gens := x (environment_store.env_gens x_1) })
      source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> FLAT_PATTERN_CONFIG_TYPE) config_pattern_cfg
    source_to_flat_recordtypeconfigseldefpattern_cfg_v -/
theorem source_to_flat_recordtypeconfigseldefpattern_cfg_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE FLAT_PATTERN_CONFIG_TYPE source_to_flat.config.pattern_cfg
      source_to_flat_recordtypeconfigseldefpattern_cfg_v := by replayed

/- HOL4: ((FLAT_PATTERN_CONFIG_TYPE --> FLAT_PATTERN_CONFIG_TYPE) --> SOURCE_TO_FLAT_CONFIG_TYPE --> SOURCE_TO_FLAT_CONFIG_TYPE)
    pattern_cfg_fupd source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v -/
theorem source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v_thm :
    Arrow (Arrow FLAT_PATTERN_CONFIG_TYPE FLAT_PATTERN_CONFIG_TYPE)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
      (fun x x_1 => { x_1 with pattern_cfg := x (source_to_flat.config.pattern_cfg x_1) })
      source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE) config_next
    source_to_flat_recordtypeconfigseldefnext_v -/
theorem source_to_flat_recordtypeconfigseldefnext_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE source_to_flat.config.next
      source_to_flat_recordtypeconfigseldefnext_v := by replayed

/- HOL4: ((SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE) --> SOURCE_TO_FLAT_CONFIG_TYPE -->
   SOURCE_TO_FLAT_CONFIG_TYPE) next_fupd source_to_flat_recordtypeconfigseldefnext_fupd_v -/
theorem source_to_flat_recordtypeconfigseldefnext_fupd_v_thm :
    Arrow (Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
      (fun x x_1 => { x_1 with next := x (source_to_flat.config.next x_1) })
      source_to_flat_recordtypeconfigseldefnext_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) config_mod_env
    source_to_flat_recordtypeconfigseldefmod_env_v -/
theorem source_to_flat_recordtypeconfigseldefmod_env_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE source_to_flat.config.mod_env
      source_to_flat_recordtypeconfigseldefmod_env_v := by replayed

/- HOL4: ((SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) --> SOURCE_TO_FLAT_CONFIG_TYPE -->
   SOURCE_TO_FLAT_CONFIG_TYPE) mod_env_fupd source_to_flat_recordtypeconfigseldefmod_env_fupd_v -/
theorem source_to_flat_recordtypeconfigseldefmod_env_fupd_v_thm :
    Arrow (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
      (fun x x_1 => { x_1 with mod_env := x (source_to_flat.config.mod_env x_1) })
      source_to_flat_recordtypeconfigseldefmod_env_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE) config_envs
    source_to_flat_recordtypeconfigseldefenvs_v -/
theorem source_to_flat_recordtypeconfigseldefenvs_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE source_to_flat.config.envs
      source_to_flat_recordtypeconfigseldefenvs_v := by replayed

/- HOL4: ((SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE) --> SOURCE_TO_FLAT_CONFIG_TYPE -->
   SOURCE_TO_FLAT_CONFIG_TYPE) envs_fupd source_to_flat_recordtypeconfigseldefenvs_fupd_v -/
theorem source_to_flat_recordtypeconfigseldefenvs_fupd_v_thm :
    Arrow (Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
      (fun x x_1 => { x_1 with envs := x (source_to_flat.config.envs x_1) })
      source_to_flat_recordtypeconfigseldefenvs_fupd_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD8 --> LIST_TYPE (LIST_TYPE WORD8)) REPLICATE rich_list_replicate_v -/
theorem rich_list_replicate_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE WORD) (LIST_TYPE (LIST_TYPE WORD)) :
        (List (word (Fin 8)) → List (List (word (Fin 8)))) → v → Prop)
      REPLICATE rich_list_replicate_v := by replayed

/- HOL4: (NUM --> DISPLAYLANG_SEXP_TYPE) word_to_display preslang_word_to_display_v -/
theorem preslang_word_to_display_v_thm :
    Arrow NUM DISPLAYLANG_SEXP_TYPE word_to_display preslang_word_to_display_v := by replayed

/- HOL4: (PRESLANG_TAP_CONFIG_TYPE --> BOOL) tap_config_explore_flag preslang_recordtypetap_configseldefexplore_flag_v -/
theorem preslang_recordtypetap_configseldefexplore_flag_v_thm :
    Arrow PRESLANG_TAP_CONFIG_TYPE BOOL tap_config.explore_flag preslang_recordtypetap_configseldefexplore_flag_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> PRESLANG_TAP_CONFIG_TYPE --> PRESLANG_TAP_CONFIG_TYPE) explore_flag_fupd
    preslang_recordtypetap_configseldefexplore_flag_fupd_v -/
theorem preslang_recordtypetap_configseldefexplore_flag_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow PRESLANG_TAP_CONFIG_TYPE PRESLANG_TAP_CONFIG_TYPE)
      (fun x x_1 => { explore_flag := x (tap_config.explore_flag x_1) })
      preslang_recordtypetap_configseldefexplore_flag_fupd_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CHAR) num_to_hex preslang_num_to_hex_v -/
theorem preslang_num_to_hex_v_thm : Arrow NUM (LIST_TYPE CHAR) num_to_hex preslang_num_to_hex_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> LABLANG_LINE_TYPE --> DISPLAYLANG_SEXP_TYPE) lab_line_to_display
    preslang_lab_line_to_display_v -/
theorem preslang_lab_line_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow LABLANG_LINE_TYPE DISPLAYLANG_SEXP_TYPE) lab_line_to_display
      preslang_lab_line_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> LABLANG_SEC_TYPE --> DISPLAYLANG_SEXP_TYPE) lab_fun_to_display
    preslang_lab_fun_to_display_v -/
theorem preslang_lab_fun_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow LABLANG_SEC_TYPE DISPLAYLANG_SEXP_TYPE) lab_fun_to_display
      preslang_lab_fun_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> LABLANG_ASM_WITH_LAB_TYPE --> DISPLAYLANG_SEXP_TYPE) lab_asm_to_display
    preslang_lab_asm_to_display_v -/
theorem preslang_lab_asm_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow LABLANG_ASM_WITH_LAB_TYPE DISPLAYLANG_SEXP_TYPE) lab_asm_to_display
      preslang_lab_asm_to_display_v := by replayed

/- HOL4: (STRING_TYPE --> NUM --> DISPLAYLANG_SEXP_TYPE) item_with_word preslang_item_with_word_v -/
theorem preslang_item_with_word_v_thm :
    Arrow STRING_TYPE (Arrow NUM DISPLAYLANG_SEXP_TYPE) item_with_word preslang_item_with_word_v := by replayed

/- HOL4: (ASM_REG_IMM_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_reg_imm_to_display preslang_asm_reg_imm_to_display_v -/
theorem preslang_asm_reg_imm_to_display_v_thm :
    Arrow ASM_REG_IMM_TYPE DISPLAYLANG_SEXP_TYPE asm_reg_imm_to_display preslang_asm_reg_imm_to_display_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_memop_to_display preslang_asm_memop_to_display_v -/
theorem preslang_asm_memop_to_display_v_thm :
    Arrow ASM_MEMOP_TYPE DISPLAYLANG_SEXP_TYPE asm_memop_to_display preslang_asm_memop_to_display_v := by replayed

/- HOL4: (ASM_INST_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_inst_to_display preslang_asm_inst_to_display_v -/
theorem preslang_asm_inst_to_display_v_thm :
    Arrow ASM_INST_TYPE DISPLAYLANG_SEXP_TYPE asm_inst_to_display preslang_asm_inst_to_display_v := by replayed

/- HOL4: (ASM_FP_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_fp_to_display preslang_asm_fp_to_display_v -/
theorem preslang_asm_fp_to_display_v_thm :
    Arrow ASM_FP_TYPE DISPLAYLANG_SEXP_TYPE asm_fp_to_display preslang_asm_fp_to_display_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_cmp_to_display preslang_asm_cmp_to_display_v -/
theorem preslang_asm_cmp_to_display_v_thm :
    Arrow ASM_CMP_TYPE DISPLAYLANG_SEXP_TYPE asm_cmp_to_display preslang_asm_cmp_to_display_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_binop_to_display preslang_asm_binop_to_display_v -/
theorem preslang_asm_binop_to_display_v_thm :
    Arrow ASM_BINOP_TYPE DISPLAYLANG_SEXP_TYPE asm_binop_to_display preslang_asm_binop_to_display_v := by replayed

/- HOL4: (ASM_ASM_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_asm_to_display preslang_asm_asm_to_display_v -/
theorem preslang_asm_asm_to_display_v_thm :
    Arrow ASM_ASM_TYPE DISPLAYLANG_SEXP_TYPE asm_asm_to_display preslang_asm_asm_to_display_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_arith_to_display preslang_asm_arith_to_display_v -/
theorem preslang_asm_arith_to_display_v_thm :
    Arrow ASM_ARITH_TYPE DISPLAYLANG_SEXP_TYPE asm_arith_to_display preslang_asm_arith_to_display_v := by replayed

/- HOL4: (ASM_ADDR_TYPE --> DISPLAYLANG_SEXP_TYPE) asm_addr_to_display preslang_asm_addr_to_display_v -/
theorem preslang_asm_addr_to_display_v_thm :
    Arrow ASM_ADDR_TYPE DISPLAYLANG_SEXP_TYPE asm_addr_to_display preslang_asm_addr_to_display_v := by replayed

/- HOL4: (SHIFT_TYPE --> NUM) hash_shift monadic_enc_hash_shift_v -/
theorem monadic_enc_hash_shift_v_thm : Arrow SHIFT_TYPE NUM hash_shift monadic_enc_hash_shift_v := by replayed

/- HOL4:  [.] (Eq NUM v3 --> Eq ASM_REG_IMM_TYPE v4 --> NUM) hash_reg_imm monadic_enc_hash_reg_imm_v -/
theorem monadic_enc_hash_reg_imm_v_thm (v3 : Nat) (v4 : reg_imm) :
    PRECONDITION (monadic_enc_hash_reg_imm_side v3 v4) →
      Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq ASM_REG_IMM_TYPE v4) NUM) hash_reg_imm
        monadic_enc_hash_reg_imm_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> NUM) hash_memop monadic_enc_hash_memop_v -/
theorem monadic_enc_hash_memop_v_thm : Arrow ASM_MEMOP_TYPE NUM hash_memop monadic_enc_hash_memop_v := by replayed

/- HOL4:  [.] (Eq NUM v10 --> Eq ASM_INST_TYPE v11 --> NUM) hash_inst monadic_enc_hash_inst_v -/
theorem monadic_enc_hash_inst_v_thm (v10 : Nat) (v11 : inst) :
    PRECONDITION (monadic_enc_hash_inst_side v10 v11) →
      Arrow (ml_translator.Eq NUM v10) (Arrow (ml_translator.Eq ASM_INST_TYPE v11) NUM) hash_inst monadic_enc_hash_inst_v := by replayed

/- HOL4: (ASM_FP_TYPE --> NUM) hash_fp monadic_enc_hash_fp_v -/
theorem monadic_enc_hash_fp_v_thm : Arrow ASM_FP_TYPE NUM hash_fp monadic_enc_hash_fp_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM) hash_cmp monadic_enc_hash_cmp_v -/
theorem monadic_enc_hash_cmp_v_thm : Arrow ASM_CMP_TYPE NUM hash_cmp monadic_enc_hash_cmp_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> NUM) hash_binop monadic_enc_hash_binop_v -/
theorem monadic_enc_hash_binop_v_thm : Arrow ASM_BINOP_TYPE NUM hash_binop monadic_enc_hash_binop_v := by replayed

/- HOL4:  [.] (Eq NUM v11 --> Eq ASM_ASM_TYPE v12 --> NUM) hash_asm monadic_enc_hash_asm_v -/
theorem monadic_enc_hash_asm_v_thm (v11 : Nat) (v12 : asm) :
    PRECONDITION (monadic_enc_hash_asm_side v11 v12) →
      Arrow (ml_translator.Eq NUM v11) (Arrow (ml_translator.Eq ASM_ASM_TYPE v12) NUM) hash_asm monadic_enc_hash_asm_v := by replayed

/- HOL4:  [.] (Eq NUM v41 --> Eq ASM_ARITH_TYPE v42 --> NUM) hash_arith monadic_enc_hash_arith_v -/
theorem monadic_enc_hash_arith_v_thm (v41 : Nat) (v42 : arith) :
    PRECONDITION (monadic_enc_hash_arith_side v41 v42) →
      Arrow (ml_translator.Eq NUM v41) (Arrow (ml_translator.Eq ASM_ARITH_TYPE v42) NUM) hash_arith
        monadic_enc_hash_arith_v := by replayed

/- HOL4: (MONADIC_ENC64_IENC_STATE_64_TYPE --> PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))))
    ienc_state_64_hash_tab_64 monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v -/
theorem monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v_thm :
    Arrow MONADIC_ENC64_IENC_STATE_64_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))))
      ienc_state_64.hash_tab_64 monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v := by replayed

/- HOL4: ((PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) -->
    PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8)))) --> MONADIC_ENC64_IENC_STATE_64_TYPE -->
   MONADIC_ENC64_IENC_STATE_64_TYPE) hash_tab_64_fupd monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v -/
theorem monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v_thm :
    Arrow
      (Arrow (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))))
        (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD)))))
      (Arrow MONADIC_ENC64_IENC_STATE_64_TYPE MONADIC_ENC64_IENC_STATE_64_TYPE)
      (fun x x_1 => { hash_tab_64 := x (ienc_state_64.hash_tab_64 x_1) })
      monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v := by replayed

/- HOL4: (MONADIC_ENC64_ENC_STATE_64_TYPE --> LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))))
    enc_state_64_hash_tab_64 monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v -/
theorem monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v_thm :
    Arrow MONADIC_ENC64_ENC_STATE_64_TYPE (LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))))
      enc_state_64.hash_tab_64 monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v := by replayed

/- HOL4: ((LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) -->
    LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8)))) --> MONADIC_ENC64_ENC_STATE_64_TYPE -->
   MONADIC_ENC64_ENC_STATE_64_TYPE) hash_tab_64_fupd monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v -/
theorem monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v_thm :
    Arrow
      (Arrow (LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))))
        (LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD)))))
      (Arrow MONADIC_ENC64_ENC_STATE_64_TYPE MONADIC_ENC64_ENC_STATE_64_TYPE)
      (fun x x_1 => { hash_tab_64 := x (enc_state_64.hash_tab_64 x_1) })
      monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v := by replayed

/- HOL4: ((ASM_ASM_TYPE --> LIST_TYPE WORD8) --> NUM --> LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE LABLANG_SEC_TYPE) enc_secs_64
    monadic_enc64_enc_secs_64_v -/
theorem monadic_enc64_enc_secs_64_v_thm :
    Arrow (Arrow ASM_ASM_TYPE (LIST_TYPE WORD))
      (Arrow NUM (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE LABLANG_SEC_TYPE))) enc_secs_64
      monadic_enc64_enc_secs_64_v := by replayed

/- HOL4: (LIST_TYPE FFI_FFINAME_TYPE --> LIST_TYPE FFI_FFINAME_TYPE --> BOOL) list_subset misc_list_subset_v -/
theorem misc_list_subset_v_thm :
    Arrow (LIST_TYPE FFI_FFINAME_TYPE) (Arrow (LIST_TYPE FFI_FFINAME_TYPE) BOOL) list_subset misc_list_subset_v := by replayed

/- HOL4: (FFI_FFINAME_TYPE --> LIST_TYPE FFI_FFINAME_TYPE --> NUM --> OPTION_TYPE NUM) find_index misc_find_index_v -/
theorem misc_find_index_v_thm :
    Arrow FFI_FFINAME_TYPE (Arrow (LIST_TYPE FFI_FFINAME_TYPE) (Arrow NUM (OPTION_TYPE NUM))) find_index misc_find_index_v := by replayed

/- HOL4: (LABLANG_ASM_WITH_LAB_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) zero_labs_acc_of
    lab_to_target_zero_labs_acc_of_v -/
theorem lab_to_target_zero_labs_acc_of_v_thm :
    Arrow LABLANG_ASM_WITH_LAB_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) zero_labs_acc_of
      lab_to_target_zero_labs_acc_of_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE LABLANG_SEC_TYPE --> BOOL) zero_labs_acc_exist
    lab_to_target_zero_labs_acc_exist_v -/
theorem lab_to_target_zero_labs_acc_exist_v_thm :
    Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) (Arrow (LIST_TYPE LABLANG_SEC_TYPE) BOOL) zero_labs_acc_exist
      lab_to_target_zero_labs_acc_exist_v := by replayed

/- HOL4: (NUM --> LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE LABLANG_SEC_TYPE) upd_lab_len lab_to_target_upd_lab_len_v -/
theorem lab_to_target_upd_lab_len_v_thm :
    Arrow NUM (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE LABLANG_SEC_TYPE)) upd_lab_len lab_to_target_upd_lab_len_v := by replayed

/- HOL4: (NUM --> LIST_TYPE LABLANG_LINE_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))) section_labels lab_to_target_section_labels_v -/
theorem lab_to_target_section_labels_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE LABLANG_LINE_TYPE)
        (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM)))))
      section_labels lab_to_target_section_labels_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LABLANG_SEC_TYPE --> BOOL) sec_ok_light lab_to_target_sec_ok_light_v -/
theorem lab_to_target_sec_ok_light_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (Arrow LABLANG_SEC_TYPE BOOL) sec_ok_light lab_to_target_sec_ok_light_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_LINE_TYPE --> NUM --> NUM) sec_length lab_to_target_sec_length_v -/
theorem lab_to_target_sec_length_v_thm :
    Arrow (LIST_TYPE LABLANG_LINE_TYPE) (Arrow NUM NUM) sec_length lab_to_target_sec_length_v := by replayed

/- HOL4: (LABLANG_SEC_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) sec_get_zero_labs_acc
    lab_to_target_sec_get_zero_labs_acc_v -/
theorem lab_to_target_sec_get_zero_labs_acc_v_thm :
    Arrow LABLANG_SEC_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) sec_get_zero_labs_acc
      lab_to_target_sec_get_zero_labs_acc_v := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> NUM --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE FFI_FFINAME_TYPE -->
   LIST_TYPE LABLANG_SEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)))) remove_labels_loop
    lab_to_target_remove_labels_loop_v -/
theorem lab_to_target_remove_labels_loop_v_thm :
    Arrow NUM
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow NUM
          (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))
            (Arrow (LIST_TYPE FFI_FFINAME_TYPE)
              (Arrow (LIST_TYPE LABLANG_SEC_TYPE)
                (OPTION_TYPE (PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)))))))))
      remove_labels_loop lab_to_target_remove_labels_loop_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> NUM) shmem_info_num_reg lab_to_target_recordtypeshmem_info_numseldefreg_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefreg_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NUM shmem_info_num.reg lab_to_target_recordtypeshmem_info_numseldefreg_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) reg_fupd
    lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with reg := x (shmem_info_num.reg x_1) }) lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> WORD8) shmem_info_num_nbytes
    lab_to_target_recordtypeshmem_info_numseldefnbytes_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefnbytes_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE WORD shmem_info_num.nbytes
      lab_to_target_recordtypeshmem_info_numseldefnbytes_v := by replayed

/- HOL4: ((WORD8 --> WORD8) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) nbytes_fupd
    lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v_thm :
    Arrow (Arrow WORD WORD) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with nbytes := x (shmem_info_num.nbytes x_1) })
      lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> NUM) shmem_info_num_exit_pc
    lab_to_target_recordtypeshmem_info_numseldefexit_pc_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefexit_pc_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NUM shmem_info_num.exit_pc
      lab_to_target_recordtypeshmem_info_numseldefexit_pc_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) exit_pc_fupd
    lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with exit_pc := x (shmem_info_num.exit_pc x_1) })
      lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> NUM) shmem_info_num_entry_pc
    lab_to_target_recordtypeshmem_info_numseldefentry_pc_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefentry_pc_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NUM shmem_info_num.entry_pc
      lab_to_target_recordtypeshmem_info_numseldefentry_pc_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) entry_pc_fupd
    lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with entry_pc := x (shmem_info_num.entry_pc x_1) })
      lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> NUM) shmem_info_num_addr_reg
    lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NUM shmem_info_num.addr_reg
      lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) addr_reg_fupd
    lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with addr_reg := x (shmem_info_num.addr_reg x_1) })
      lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> INT) shmem_info_num_addr_off
    lab_to_target_recordtypeshmem_info_numseldefaddr_off_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefaddr_off_v_thm :
    Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE INT shmem_info_num.addr_off
      lab_to_target_recordtypeshmem_info_numseldefaddr_off_v := by replayed

/- HOL4: ((INT --> INT) --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) addr_off_fupd
    lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v -/
theorem lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v_thm :
    Arrow (Arrow INT INT) (Arrow LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
      (fun x x_1 => { x_1 with addr_off := x (shmem_info_num.addr_off x_1) })
      lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) config_shmem_extra
    lab_to_target_recordtypeconfigseldefshmem_extra_v -/
theorem lab_to_target_recordtypeconfigseldefshmem_extra_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) lab_to_target.config.shmem_extra
      lab_to_target_recordtypeconfigseldefshmem_extra_v := by replayed

/- HOL4: ((LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE --> LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) -->
   LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) shmem_extra_fupd
    lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE) (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE))
      (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with shmem_extra := x (lab_to_target.config.shmem_extra x_1) })
      lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) config_sec_pos_len
    lab_to_target_recordtypeconfigseldefsec_pos_len_v -/
theorem lab_to_target_recordtypeconfigseldefsec_pos_len_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
      lab_to_target.config.sec_pos_len lab_to_target_recordtypeconfigseldefsec_pos_len_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) -->
   LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) sec_pos_len_fupd
    lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v_thm :
    Arrow
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
        (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))))
      (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with sec_pos_len := x (lab_to_target.config.sec_pos_len x_1) })
      lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> NUM) config_pos lab_to_target_recordtypeconfigseldefpos_v -/
theorem lab_to_target_recordtypeconfigseldefpos_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE NUM lab_to_target.config.pos lab_to_target_recordtypeconfigseldefpos_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) pos_fupd
    lab_to_target_recordtypeconfigseldefpos_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefpos_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with pos := x (lab_to_target.config.pos x_1) }) lab_to_target_recordtypeconfigseldefpos_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) config_labels
    lab_to_target_recordtypeconfigseldeflabels_v -/
theorem lab_to_target_recordtypeconfigseldeflabels_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) lab_to_target.config.labels
      lab_to_target_recordtypeconfigseldeflabels_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) --> LAB_TO_TARGET_CONFIG_TYPE -->
   LAB_TO_TARGET_CONFIG_TYPE) labels_fupd lab_to_target_recordtypeconfigseldeflabels_fupd_v -/
theorem lab_to_target_recordtypeconfigseldeflabels_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)))
      (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with labels := x (lab_to_target.config.labels x_1) })
      lab_to_target_recordtypeconfigseldeflabels_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> NUM) config_init_clock lab_to_target_recordtypeconfigseldefinit_clock_v -/
theorem lab_to_target_recordtypeconfigseldefinit_clock_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE NUM lab_to_target.config.init_clock lab_to_target_recordtypeconfigseldefinit_clock_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) init_clock_fupd
    lab_to_target_recordtypeconfigseldefinit_clock_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefinit_clock_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with init_clock := x (lab_to_target.config.init_clock x_1) })
      lab_to_target_recordtypeconfigseldefinit_clock_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> NUM) config_hash_size lab_to_target_recordtypeconfigseldefhash_size_v -/
theorem lab_to_target_recordtypeconfigseldefhash_size_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE NUM lab_to_target.config.hash_size lab_to_target_recordtypeconfigseldefhash_size_v := by replayed

/- HOL4: ((NUM --> NUM) --> LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) hash_size_fupd
    lab_to_target_recordtypeconfigseldefhash_size_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefhash_size_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with hash_size := x (lab_to_target.config.hash_size x_1) })
      lab_to_target_recordtypeconfigseldefhash_size_fupd_v := by replayed

/- HOL4: (LAB_TO_TARGET_CONFIG_TYPE --> OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE)) config_ffi_names
    lab_to_target_recordtypeconfigseldefffi_names_v -/
theorem lab_to_target_recordtypeconfigseldefffi_names_v_thm :
    Arrow LAB_TO_TARGET_CONFIG_TYPE (OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE)) lab_to_target.config.ffi_names
      lab_to_target_recordtypeconfigseldefffi_names_v := by replayed

/- HOL4: ((OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE) --> OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE)) -->
   LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) ffi_names_fupd
    lab_to_target_recordtypeconfigseldefffi_names_fupd_v -/
theorem lab_to_target_recordtypeconfigseldefffi_names_fupd_v_thm :
    Arrow (Arrow (OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE)) (OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE)))
      (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE)
      (fun x x_1 => { x_1 with ffi_names := x (lab_to_target.config.ffi_names x_1) })
      lab_to_target_recordtypeconfigseldefffi_names_fupd_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE WORD8) prog_to_bytes lab_to_target_prog_to_bytes_v -/
theorem lab_to_target_prog_to_bytes_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE WORD) prog_to_bytes lab_to_target_prog_to_bytes_v := by replayed

/- HOL4: (LIST_TYPE WORD8 --> LIST_TYPE LABLANG_LINE_TYPE --> LIST_TYPE LABLANG_LINE_TYPE --> LIST_TYPE LABLANG_LINE_TYPE)
    pad_section lab_to_target_pad_section_v -/
theorem lab_to_target_pad_section_v_thm :
    Arrow (LIST_TYPE WORD)
      (Arrow (LIST_TYPE LABLANG_LINE_TYPE) (Arrow (LIST_TYPE LABLANG_LINE_TYPE) (LIST_TYPE LABLANG_LINE_TYPE)))
      pad_section lab_to_target_pad_section_v := by replayed

/- HOL4: (LIST_TYPE WORD8 --> LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE LABLANG_SEC_TYPE) pad_code lab_to_target_pad_code_v -/
theorem lab_to_target_pad_code_v_thm :
    Arrow (LIST_TYPE WORD) (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE LABLANG_SEC_TYPE)) pad_code
      lab_to_target_pad_code_v := by replayed

/- HOL4: (LIST_TYPE WORD8 --> NUM --> LIST_TYPE WORD8 --> LIST_TYPE WORD8) pad_bytes lab_to_target_pad_bytes_v -/
theorem lab_to_target_pad_bytes_v_thm :
    Arrow (LIST_TYPE WORD : List (word (Fin 8)) → v → Prop)
      (Arrow NUM (Arrow (LIST_TYPE WORD) (LIST_TYPE WORD)) : (Nat → List (word (Fin 8)) → List (word (Fin 8))) → v → Prop)
      pad_bytes lab_to_target_pad_bytes_v := by replayed

/- HOL4: (FFI_FFINAME_TYPE --> LIST_TYPE FFI_FFINAME_TYPE --> LIST_TYPE FFI_FFINAME_TYPE) list_add_if_fresh
    lab_to_target_list_add_if_fresh_v -/
theorem lab_to_target_list_add_if_fresh_v_thm :
    Arrow FFI_FFINAME_TYPE (Arrow (LIST_TYPE FFI_FFINAME_TYPE) (LIST_TYPE FFI_FFINAME_TYPE)) list_add_if_fresh
      lab_to_target_list_add_if_fresh_v := by replayed

/- HOL4: (NUM --> LIST_TYPE LABLANG_LINE_TYPE --> LIST_TYPE LABLANG_LINE_TYPE --> PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) NUM)
    lines_upd_lab_len lab_to_target_lines_upd_lab_len_v -/
theorem lab_to_target_lines_upd_lab_len_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE LABLANG_LINE_TYPE)
        (Arrow (LIST_TYPE LABLANG_LINE_TYPE) (PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) NUM)))
      lines_upd_lab_len lab_to_target_lines_upd_lab_len_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LABLANG_LINE_TYPE --> BOOL) line_ok_light lab_to_target_line_ok_light_v -/
theorem lab_to_target_line_ok_light_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (Arrow LABLANG_LINE_TYPE BOOL) line_ok_light lab_to_target_line_ok_light_v := by replayed

/- HOL4: (LABLANG_LINE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) line_get_zero_labs_acc
    lab_to_target_line_get_zero_labs_acc_v -/
theorem lab_to_target_line_get_zero_labs_acc_v_thm :
    Arrow LABLANG_LINE_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) line_get_zero_labs_acc
      lab_to_target_line_get_zero_labs_acc_v := by replayed

/- HOL4: (LABLANG_LINE_TYPE --> LIST_TYPE WORD8) line_bytes lab_to_target_line_bytes_v -/
theorem lab_to_target_line_bytes_v_thm :
    Arrow LABLANG_LINE_TYPE (LIST_TYPE WORD) line_bytes lab_to_target_line_bytes_v := by replayed

/- HOL4: (INT --> LABLANG_ASM_WITH_LAB_TYPE --> ASM_ASM_TYPE) lab_inst lab_to_target_lab_inst_v -/
theorem lab_to_target_lab_inst_v_thm :
    Arrow INT (Arrow LABLANG_ASM_WITH_LAB_TYPE ASM_ASM_TYPE) lab_inst lab_to_target_lab_inst_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) get_zero_labs_acc lab_to_target_get_zero_labs_acc_v -/
theorem lab_to_target_get_zero_labs_acc_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) get_zero_labs_acc lab_to_target_get_zero_labs_acc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) get_symbols
    lab_to_target_get_symbols_v -/
theorem lab_to_target_get_symbols_v_thm :
    Arrow NUM (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))) get_symbols
      lab_to_target_get_symbols_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> NUM --> LIST_TYPE FFI_FFINAME_TYPE --> LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE -->
   PAIR_TYPE (LIST_TYPE FFI_FFINAME_TYPE) (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)) get_shmem_info
    lab_to_target_get_shmem_info_v -/
theorem lab_to_target_get_shmem_info_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE)
      (Arrow NUM
        (Arrow (LIST_TYPE FFI_FFINAME_TYPE)
          (Arrow (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)
            (PAIR_TYPE (LIST_TYPE FFI_FFINAME_TYPE) (LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE)))))
      get_shmem_info lab_to_target_get_shmem_info_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> PAIR_TYPE FFI_SHMEM_OP_TYPE WORD8) get_memop_info lab_to_target_get_memop_info_v -/
theorem lab_to_target_get_memop_info_v_thm :
    Arrow ASM_MEMOP_TYPE (PAIR_TYPE FFI_SHMEM_OP_TYPE WORD) get_memop_info lab_to_target_get_memop_info_v := by replayed

/- HOL4: (LABLANG_ASM_WITH_LAB_TYPE --> LABLANG_LAB_TYPE) get_label lab_to_target_get_label_v -/
theorem lab_to_target_get_label_v_thm :
    Arrow LABLANG_ASM_WITH_LAB_TYPE LABLANG_LAB_TYPE get_label lab_to_target_get_label_v := by replayed

/- HOL4: (LABLANG_ASM_WITH_LAB_TYPE --> LIST_TYPE FFI_FFINAME_TYPE --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> NUM --> INT)
    get_jump_offset lab_to_target_get_jump_offset_v -/
theorem lab_to_target_get_jump_offset_v_thm :
    Arrow LABLANG_ASM_WITH_LAB_TYPE
      (Arrow (LIST_TYPE FFI_FFINAME_TYPE) (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) (Arrow NUM INT))) get_jump_offset
      lab_to_target_get_jump_offset_v := by replayed

/- HOL4: (LIST_TYPE FFI_FFINAME_TYPE --> FFI_FFINAME_TYPE --> NUM) get_ffi_index lab_to_target_get_ffi_index_v -/
theorem lab_to_target_get_ffi_index_v_thm :
    Arrow (LIST_TYPE FFI_FFINAME_TYPE) (Arrow FFI_FFINAME_TYPE NUM) get_ffi_index lab_to_target_get_ffi_index_v := by replayed

/- HOL4: (LABLANG_LAB_TYPE --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> NUM) find_pos lab_to_target_find_pos_v -/
theorem lab_to_target_find_pos_v_thm :
    Arrow LABLANG_LAB_TYPE (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) NUM) find_pos lab_to_target_find_pos_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE FFI_FFINAME_TYPE) find_ffi_names lab_to_target_find_ffi_names_v -/
theorem lab_to_target_find_ffi_names_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE FFI_FFINAME_TYPE) find_ffi_names lab_to_target_find_ffi_names_v := by replayed

/- HOL4: NUM ffi_offset lab_to_target_ffi_offset_v -/
theorem lab_to_target_ffi_offset_v_thm : NUM ffi_offset lab_to_target_ffi_offset_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE FFI_FFINAME_TYPE -->
   (ASM_ASM_TYPE --> LIST_TYPE WORD8) --> LIST_TYPE LABLANG_SEC_TYPE --> PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) BOOL)
    enc_secs_again lab_to_target_enc_secs_again_v -/
theorem lab_to_target_enc_secs_again_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))
        (Arrow (LIST_TYPE FFI_FFINAME_TYPE)
          (Arrow (Arrow ASM_ASM_TYPE (LIST_TYPE WORD))
            (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) BOOL)))))
      enc_secs_again lab_to_target_enc_secs_again_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE FFI_FFINAME_TYPE --> NUM -->
   (ASM_ASM_TYPE --> LIST_TYPE WORD8) --> LIST_TYPE LABLANG_LINE_TYPE -->
   PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) BOOL --> PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) (PAIR_TYPE NUM BOOL))
    enc_lines_again lab_to_target_enc_lines_again_v -/
theorem lab_to_target_enc_lines_again_v_thm :
    Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))
      (Arrow (LIST_TYPE FFI_FFINAME_TYPE)
        (Arrow NUM
          (Arrow (Arrow ASM_ASM_TYPE (LIST_TYPE WORD))
            (Arrow (LIST_TYPE LABLANG_LINE_TYPE)
              (Arrow (PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) BOOL)
                (PAIR_TYPE (LIST_TYPE LABLANG_LINE_TYPE) (PAIR_TYPE NUM BOOL)))))))
      enc_lines_again lab_to_target_enc_lines_again_v := by replayed

/- HOL4: (NUM --> LIST_TYPE LABLANG_SEC_TYPE --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) -->
   SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) compute_labels_alt lab_to_target_compute_labels_alt_v -/
theorem lab_to_target_compute_labels_alt_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE LABLANG_SEC_TYPE)
        (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))))
      compute_labels_alt lab_to_target_compute_labels_alt_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE --> LIST_TYPE LABLANG_SEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) LAB_TO_TARGET_CONFIG_TYPE)) compile lab_to_target_compile_v -/
theorem lab_to_target_compile_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow LAB_TO_TARGET_CONFIG_TYPE
        (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) LAB_TO_TARGET_CONFIG_TYPE))))
      compile lab_to_target_compile_v := by replayed

/- HOL4: (LABLANG_ASM_OR_SHMEM_TYPE --> ASM_ASM_TYPE) compile_shmem lab_to_target_compile_shmem_v -/
theorem lab_to_target_compile_shmem_v_thm :
    Arrow LABLANG_ASM_OR_SHMEM_TYPE ASM_ASM_TYPE compile_shmem lab_to_target_compile_shmem_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE --> LIST_TYPE LABLANG_SEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) LAB_TO_TARGET_CONFIG_TYPE)) compile_lab lab_to_target_compile_lab_v -/
theorem lab_to_target_compile_lab_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow LAB_TO_TARGET_CONFIG_TYPE
        (Arrow (LIST_TYPE LABLANG_SEC_TYPE) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) LAB_TO_TARGET_CONFIG_TYPE))))
      compile_lab lab_to_target_compile_lab_v := by replayed

/- HOL4: (LIST_TYPE WORD8 --> LIST_TYPE LABLANG_LINE_TYPE --> LIST_TYPE LABLANG_LINE_TYPE) add_nop lab_to_target_add_nop_v -/
theorem lab_to_target_add_nop_v_thm :
    Arrow (LIST_TYPE WORD) (Arrow (LIST_TYPE LABLANG_LINE_TYPE) (LIST_TYPE LABLANG_LINE_TYPE)) add_nop
      lab_to_target_add_nop_v := by replayed

/- HOL4: (LABLANG_LINE_TYPE --> BOOL) not_skip lab_filter_not_skip_v -/
theorem lab_filter_not_skip_v_thm : Arrow LABLANG_LINE_TYPE BOOL not_skip lab_filter_not_skip_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE LABLANG_SEC_TYPE) filter_skip lab_filter_filter_skip_v -/
theorem lab_filter_filter_skip_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE) (LIST_TYPE LABLANG_SEC_TYPE) filter_skip lab_filter_filter_skip_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «hash_tab_64»); nexp; xexp])
    (MONAD UNIT_TYPE MONADIC_ENC64_STATE_EXN_64_TYPE (update_hash_tab_64 n x))
    ((λrefs. ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) init_hash_tab_64 refs.hash_tab_64 * emp),p) -/
theorem hash_tab_64_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_hash_tab_64 : v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : List (asm × List (word (Fin 8)))) (ro : Prop) (st : enc_state_64) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "hash_tab_64"))) = some init_hash_tab_64 →
        Eval env nexp (NUM n) →
          Eval env xexp (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD)) x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "hash_tab_64"))), nexp, xexp])
              (MONAD UNIT_TYPE MONADIC_ENC64_STATE_EXN_64_TYPE (update_hash_tab_64 n x))
              (fun refs =>
                STAR
                  (ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) init_hash_tab_64
                    (enc_state_64.hash_tab_64 refs))
                  emp,
                p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «hash_tab_64»); nexp])
    (MONAD (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) MONADIC_ENC64_STATE_EXN_64_TYPE (hash_tab_64_sub n))
    ((λrefs. ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) init_hash_tab_64 refs.hash_tab_64 * emp),p) -/
theorem hash_tab_64_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_hash_tab_64 : v) (nexp : ast.exp) (n : Nat) (ro : Prop) (st : enc_state_64) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "hash_tab_64"))) = some init_hash_tab_64 →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "hash_tab_64"))), nexp])
            (MONAD (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) MONADIC_ENC64_STATE_EXN_64_TYPE
              (hash_tab_64_sub n))
            (fun refs =>
              STAR
                (ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) init_hash_tab_64
                  (enc_state_64.hash_tab_64 refs))
                emp,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «hash_tab_64») = SOME init_hash_tab_64 ⇒
    EvalM ro env st (App Alength [Var (Short «hash_tab_64»)])
      (MONAD NUM MONADIC_ENC64_STATE_EXN_64_TYPE hash_tab_64_length)
      ((λrefs. ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) init_hash_tab_64 refs.hash_tab_64 * emp),
       p) -/
theorem hash_tab_64_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_hash_tab_64 : v) (ro : Prop) (st : enc_state_64) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "hash_tab_64"))) = some init_hash_tab_64 →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "hash_tab_64")))])
        (MONAD NUM MONADIC_ENC64_STATE_EXN_64_TYPE hash_tab_64_length)
        (fun refs =>
          STAR
            (ARRAY_REL (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) init_hash_tab_64
              (enc_state_64.hash_tab_64 refs))
            emp,
          p) := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> NUM --> SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE FFI_FFINAME_TYPE -->
   NUM --> LIST_TYPE LABLANG_SEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM)))) remove_labels_hash
    from_labprog_remove_labels_hash_v -/
theorem from_labprog_remove_labels_hash_v_thm :
    Arrow NUM
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow NUM
          (Arrow (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))
            (Arrow (LIST_TYPE FFI_FFINAME_TYPE)
              (Arrow NUM
                (Arrow (LIST_TYPE LABLANG_SEC_TYPE)
                  (OPTION_TYPE (PAIR_TYPE (LIST_TYPE LABLANG_SEC_TYPE) (SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM))))))))))
      remove_labels_hash from_labprog_remove_labels_hash_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> NUM) config_pat_heuristic flat_pattern_recordtypeconfigseldefpat_heuristic_v -/
theorem flat_pattern_recordtypeconfigseldefpat_heuristic_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE NUM flat_pattern.config.pat_heuristic
      flat_pattern_recordtypeconfigseldefpat_heuristic_v := by replayed

end from_labProg
