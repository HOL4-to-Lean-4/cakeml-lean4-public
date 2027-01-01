import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.StackNames
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Replay.FromStackProofs13
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_stackProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE ASM_CMP_TYPE ASM_INST_TYPE ASM_REG_IMM_TYPE)
open asm (arch_width asm_config cmp inst reg_imm)
open backend (from_stack)
open backend_common (data_num_stubs metadata stack_num_stubs word_num_stubs)
open bvl_to_bvi (AllocGlobal_location InitGlobals_location)
open data_to_word (gc_kind get_gen_size shift_length small_shift_length)
open displayLang (sExp)
open explorerProg (BACKEND_COMMON_METADATA_TYPE DISPLAYLANG_SEXP_TYPE)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE LABLANG_LINE_TYPE LABLANG_SEC_TYPE STACK_TO_LAB_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open labLang (line sec)
open misc (UPDATE_LIST app_list tlookup)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE WORD)
open mlstring (mlstring)
open presLang (stack_fun_to_display stack_prog_to_display stack_prog_to_display_list stack_seqs store_name_to_display)
open semanticPrimitives (v)
open stackLang (gc_stub_location list_Seq prog store_name)
open stack_alloc (SetNewTrigger clear_top_inst memcpy_code next_lab stubs word_gc_code word_gc_move_bitmap_code word_gc_move_bitmaps_code word_gc_move_code word_gc_move_list_code word_gc_move_loop_code word_gc_move_roots_bitmaps_code word_gc_partial_or_full word_gen_gc_move_bitmap_code word_gen_gc_move_bitmaps_code word_gen_gc_move_code word_gen_gc_move_data_code word_gen_gc_move_list_code word_gen_gc_move_loop_code word_gen_gc_move_refs_code word_gen_gc_move_roots_bitmaps_code word_gen_gc_partial_move_bitmap_code word_gen_gc_partial_move_bitmaps_code word_gen_gc_partial_move_code word_gen_gc_partial_move_data_code word_gen_gc_partial_move_list_code word_gen_gc_partial_move_ref_list_code word_gen_gc_partial_move_roots_bitmaps_code)
open stack_names (dest_find_name inst_find_name ri_find_name)
open stack_rawcall (collect_info comp_seq comp_top dest_case seq_stack_alloc)
open stack_remove (copy_each copy_loop downshift halt_inst init_code init_memory init_stubs max_stack_alloc single_stack_alloc single_stack_free stack_alloc stack_err_lab stack_free stack_load stack_store store_init store_list store_list_code store_offset store_pos upshift word_offset)
open stack_to_lab (compile_jump compile_no_stubs find_lab flatten is_Seq is_gen_gc negate prog_to_section)
open std_prelude (APP_LIST_TYPE OPTION_TYPE SUM_TYPE)

/- HOL4: (LIST_TYPE STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) list_Seq stacklang_list_seq_v -/
theorem stacklang_list_seq_v_thm :
    Arrow (LIST_TYPE STACKLANG_PROG_TYPE) STACKLANG_PROG_TYPE list_Seq stacklang_list_seq_v := by replayed

/- HOL4: NUM gc_stub_location stacklang_gc_stub_location_v -/
theorem stacklang_gc_stub_location_v_thm : NUM gc_stub_location stacklang_gc_stub_location_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE) --> LABLANG_SEC_TYPE) prog_to_section
    stack_to_lab_prog_to_section_v -/
theorem stack_to_lab_prog_to_section_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) LABLANG_SEC_TYPE prog_to_section
      stack_to_lab_prog_to_section_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> ASM_CMP_TYPE) negate stack_to_lab_negate_v -/
theorem stack_to_lab_negate_v_thm : Arrow ASM_CMP_TYPE ASM_CMP_TYPE negate stack_to_lab_negate_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> BOOL) is_Seq stack_to_lab_is_seq_v -/
theorem stack_to_lab_is_seq_v_thm : Arrow STACKLANG_PROG_TYPE BOOL is_Seq stack_to_lab_is_seq_v := by replayed

/- HOL4: (DATA_TO_WORD_GC_KIND_TYPE --> BOOL) is_gen_gc stack_to_lab_is_gen_gc_v -/
theorem stack_to_lab_is_gen_gc_v_thm :
    Arrow DATA_TO_WORD_GC_KIND_TYPE BOOL is_gen_gc stack_to_lab_is_gen_gc_v := by replayed

/- HOL4: (BOOL --> STACKLANG_PROG_TYPE --> NUM --> NUM --> LIST_TYPE NUM --> LIST_TYPE NUM -->
   PAIR_TYPE (APP_LIST_TYPE LABLANG_LINE_TYPE) (PAIR_TYPE BOOL NUM)) flatten stack_to_lab_flatten_v -/
theorem stack_to_lab_flatten_v_thm :
    Arrow BOOL
      (Arrow STACKLANG_PROG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow (LIST_TYPE NUM)
              (Arrow (LIST_TYPE NUM) (PAIR_TYPE (APP_LIST_TYPE LABLANG_LINE_TYPE) (PAIR_TYPE BOOL NUM)))))))
      flatten stack_to_lab_flatten_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> NUM) find_lab stack_to_lab_find_lab_v -/
theorem stack_to_lab_find_lab_v_thm : Arrow NUM (Arrow (LIST_TYPE NUM) NUM) find_lab stack_to_lab_find_lab_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> STACK_TO_LAB_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM -->
   PAIR_TYPE INT INT --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) -->
   LIST_TYPE LABLANG_SEC_TYPE) compile stack_to_lab_compile_v -/
theorem stack_to_lab_compile_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow STACK_TO_LAB_CONFIG_TYPE
        (Arrow DATA_TO_WORD_CONFIG_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow (PAIR_TYPE INT INT)
                (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
                  (LIST_TYPE LABLANG_SEC_TYPE)))))))
      stack_to_lab.compile stack_to_lab_compile_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> SPTREE_SPT_TYPE NUM --> BOOL --> PAIR_TYPE INT INT --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) --> LIST_TYPE LABLANG_SEC_TYPE)
    compile_no_stubs stack_to_lab_compile_no_stubs_v -/
theorem stack_to_lab_compile_no_stubs_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow (SPTREE_SPT_TYPE NUM)
        (Arrow BOOL
          (Arrow (PAIR_TYPE INT INT)
            (Arrow NUM
              (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
                (LIST_TYPE LABLANG_SEC_TYPE))))))
      compile_no_stubs stack_to_lab_compile_no_stubs_v := by replayed

/- HOL4: (SUM_TYPE NUM NUM --> LABLANG_LINE_TYPE) compile_jump stack_to_lab_compile_jump_v -/
theorem stack_to_lab_compile_jump_v_thm :
    Arrow (SUM_TYPE NUM NUM) LABLANG_LINE_TYPE compile_jump stack_to_lab_compile_jump_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> INT) word_offset stack_remove_word_offset_v -/
theorem stack_remove_word_offset_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM INT) word_offset stack_remove_word_offset_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) upshift stack_remove_upshift_v -/
theorem stack_remove_upshift_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) upshift stack_remove_upshift_v := by replayed

/- HOL4: (STACKLANG_STORE_NAME_TYPE --> NUM) store_pos stack_remove_store_pos_v -/
theorem stack_remove_store_pos_v_thm :
    Arrow STACKLANG_STORE_NAME_TYPE NUM store_pos stack_remove_store_pos_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> STACKLANG_STORE_NAME_TYPE --> INT) store_offset stack_remove_store_offset_v -/
theorem stack_remove_store_offset_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow STACKLANG_STORE_NAME_TYPE INT) store_offset stack_remove_store_offset_v := by replayed

/- HOL4: LIST_TYPE STACKLANG_STORE_NAME_TYPE store_list stack_remove_store_list_v -/
theorem stack_remove_store_list_v_thm :
    LIST_TYPE STACKLANG_STORE_NAME_TYPE store_list stack_remove_store_list_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> LIST_TYPE (SUM_TYPE INT NUM) --> STACKLANG_PROG_TYPE) store_list_code
    stack_remove_store_list_code_v -/
theorem stack_remove_store_list_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE (SUM_TYPE INT NUM)) STACKLANG_PROG_TYPE)))
      store_list_code stack_remove_store_list_code_v := by replayed

/- HOL4: (BOOL --> NUM --> STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM) store_init stack_remove_store_init_v -/
theorem stack_remove_store_init_v_thm :
    Arrow BOOL (Arrow NUM (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))) store_init stack_remove_store_init_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> NUM --> STACKLANG_PROG_TYPE) stack_store stack_remove_stack_store_v -/
theorem stack_remove_stack_store_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE))) stack_store
      stack_remove_stack_store_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) stack_load stack_remove_stack_load_v -/
theorem stack_remove_stack_load_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) stack_load stack_remove_stack_load_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) stack_free stack_remove_stack_free_v -/
theorem stack_remove_stack_free_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) stack_free stack_remove_stack_free_v := by replayed

/- HOL4: NUM stack_err_lab stack_remove_stack_err_lab_v -/
theorem stack_remove_stack_err_lab_v_thm : NUM stack_err_lab stack_remove_stack_err_lab_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> NUM --> NUM --> STACKLANG_PROG_TYPE) stack_alloc stack_remove_stack_alloc_v -/
theorem stack_remove_stack_alloc_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow BOOL (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE))) stack_alloc
      stack_remove_stack_alloc_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) single_stack_free stack_remove_single_stack_free_v -/
theorem stack_remove_single_stack_free_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) single_stack_free
      stack_remove_single_stack_free_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> NUM --> NUM --> STACKLANG_PROG_TYPE) single_stack_alloc
    stack_remove_single_stack_alloc_v -/
theorem stack_remove_single_stack_alloc_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow BOOL (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE))) single_stack_alloc
      stack_remove_single_stack_alloc_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> PAIR_TYPE INT INT --> NUM --> PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b) -->
   PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)) prog_comp stack_remove_prog_comp_v -/
theorem stack_remove_prog_comp_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow BOOL
        (Arrow (PAIR_TYPE INT INT)
          (Arrow NUM
            (Arrow (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)) (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b))))))
      stack_remove.prog_comp stack_remove_prog_comp_v := by replayed

/- HOL4: NUM max_stack_alloc stack_remove_max_stack_alloc_v -/
theorem stack_remove_max_stack_alloc_v_thm : NUM max_stack_alloc stack_remove_max_stack_alloc_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> NUM --> NUM --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) init_stubs
    stack_remove_init_stubs_v -/
theorem stack_remove_init_stubs_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow BOOL
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))))))
      init_stubs stack_remove_init_stubs_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> LIST_TYPE (SUM_TYPE INT NUM) --> STACKLANG_PROG_TYPE) init_memory
    stack_remove_init_memory_v -/
theorem stack_remove_init_memory_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow (LIST_TYPE (SUM_TYPE INT NUM)) STACKLANG_PROG_TYPE)) init_memory
      stack_remove_init_memory_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> NUM --> NUM --> STACKLANG_PROG_TYPE) init_code stack_remove_init_code_v -/
theorem stack_remove_init_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow BOOL (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE))) init_code stack_remove_init_code_v := by replayed

/- HOL4: (INT --> STACKLANG_PROG_TYPE) halt_inst stack_remove_halt_inst_v -/
theorem stack_remove_halt_inst_v_thm : Arrow INT STACKLANG_PROG_TYPE halt_inst stack_remove_halt_inst_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) downshift stack_remove_downshift_v -/
theorem stack_remove_downshift_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) downshift stack_remove_downshift_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) copy_loop stack_remove_copy_loop_v -/
theorem stack_remove_copy_loop_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) copy_loop stack_remove_copy_loop_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) copy_each stack_remove_copy_each_v -/
theorem stack_remove_copy_each_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) copy_each stack_remove_copy_each_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> PAIR_TYPE INT INT --> BOOL --> NUM --> NUM --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) compile
    stack_remove_compile_v -/
theorem stack_remove_compile_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow BOOL
        (Arrow (PAIR_TYPE INT INT)
          (Arrow BOOL
            (Arrow NUM
              (Arrow NUM
                (Arrow NUM
                  (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
                    (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))))))))
      stack_remove.compile stack_remove_compile_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> PAIR_TYPE INT INT --> NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) comp
    stack_remove_comp_v -/
theorem stack_remove_comp_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow BOOL (Arrow (PAIR_TYPE INT INT) (Arrow NUM (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE))))
      stack_remove.comp stack_remove_comp_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> OPTION_TYPE NUM) seq_stack_alloc stack_rawcall_seq_stack_alloc_v -/
theorem stack_rawcall_seq_stack_alloc_v_thm :
    Arrow STACKLANG_PROG_TYPE (OPTION_TYPE NUM) seq_stack_alloc stack_rawcall_seq_stack_alloc_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE --> OPTION_TYPE (PAIR_TYPE NUM NUM)) dest_case stack_rawcall_dest_case_v -/
theorem stack_rawcall_dest_case_v_thm :
    Arrow STACKLANG_PROG_TYPE (Arrow STACKLANG_PROG_TYPE (OPTION_TYPE (PAIR_TYPE NUM NUM))) dest_case
      stack_rawcall_dest_case_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a)) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a))) compile stack_rawcall_compile_v -/
theorem stack_rawcall_compile_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a)))
      (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a))) stack_rawcall.compile stack_rawcall_compile_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) comp stack_rawcall_comp_v -/
theorem stack_rawcall_comp_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE) stack_rawcall.comp stack_rawcall_comp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) comp_top stack_rawcall_comp_top_v -/
theorem stack_rawcall_comp_top_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE) comp_top stack_rawcall_comp_top_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE --> SPTREE_SPT_TYPE NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE)
    comp_seq stack_rawcall_comp_seq_v -/
theorem stack_rawcall_comp_seq_v_thm :
    Arrow STACKLANG_PROG_TYPE
      (Arrow STACKLANG_PROG_TYPE (Arrow (SPTREE_SPT_TYPE NUM) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE))) comp_seq
      stack_rawcall_comp_seq_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a)) --> SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM)
    collect_info stack_rawcall_collect_info_v -/
theorem stack_rawcall_collect_info_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a)))
      (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) collect_info stack_rawcall_collect_info_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> ASM_REG_IMM_TYPE --> ASM_REG_IMM_TYPE) ri_find_name stack_names_ri_find_name_v -/
theorem stack_names_ri_find_name_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow ASM_REG_IMM_TYPE ASM_REG_IMM_TYPE) ri_find_name stack_names_ri_find_name_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b) -->
   PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)) prog_comp stack_names_prog_comp_v -/
theorem stack_names_prog_comp_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (SPTREE_SPT_TYPE NUM)
      (Arrow (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)) (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)))
      stack_names.prog_comp stack_names_prog_comp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> ASM_INST_TYPE --> ASM_INST_TYPE) inst_find_name stack_names_inst_find_name_v -/
theorem stack_names_inst_find_name_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow ASM_INST_TYPE ASM_INST_TYPE) inst_find_name stack_names_inst_find_name_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> SUM_TYPE NUM NUM --> SUM_TYPE NUM NUM) dest_find_name stack_names_dest_find_name_v -/
theorem stack_names_dest_find_name_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow (SUM_TYPE NUM NUM) (SUM_TYPE NUM NUM)) dest_find_name stack_names_dest_find_name_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)) -->
   LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b))) compile stack_names_compile_v -/
theorem stack_names_compile_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (SPTREE_SPT_TYPE NUM)
      (Arrow (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b)))
        (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STACKLANG_PROG_TYPE b))))
      stack_names.compile stack_names_compile_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) comp stack_names_comp_v -/
theorem stack_names_comp_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE) stack_names.comp stack_names_comp_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_roots_bitmaps_code
    stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE)
      word_gen_gc_partial_move_roots_bitmaps_code stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_ref_list_code
    stack_alloc_word_gen_gc_partial_move_ref_list_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_ref_list_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_ref_list_code
      stack_alloc_word_gen_gc_partial_move_ref_list_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_list_code
    stack_alloc_word_gen_gc_partial_move_list_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_list_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_list_code
      stack_alloc_word_gen_gc_partial_move_list_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_data_code
    stack_alloc_word_gen_gc_partial_move_data_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_data_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_data_code
      stack_alloc_word_gen_gc_partial_move_data_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_code
    stack_alloc_word_gen_gc_partial_move_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_code
      stack_alloc_word_gen_gc_partial_move_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_bitmaps_code
    stack_alloc_word_gen_gc_partial_move_bitmaps_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_bitmaps_code
      stack_alloc_word_gen_gc_partial_move_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_partial_move_bitmap_code
    stack_alloc_word_gen_gc_partial_move_bitmap_code_v -/
theorem stack_alloc_word_gen_gc_partial_move_bitmap_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_partial_move_bitmap_code
      stack_alloc_word_gen_gc_partial_move_bitmap_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_roots_bitmaps_code
    stack_alloc_word_gen_gc_move_roots_bitmaps_code_v -/
theorem stack_alloc_word_gen_gc_move_roots_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_roots_bitmaps_code
      stack_alloc_word_gen_gc_move_roots_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_refs_code
    stack_alloc_word_gen_gc_move_refs_code_v -/
theorem stack_alloc_word_gen_gc_move_refs_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_refs_code
      stack_alloc_word_gen_gc_move_refs_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_loop_code
    stack_alloc_word_gen_gc_move_loop_code_v -/
theorem stack_alloc_word_gen_gc_move_loop_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_loop_code
      stack_alloc_word_gen_gc_move_loop_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_list_code
    stack_alloc_word_gen_gc_move_list_code_v -/
theorem stack_alloc_word_gen_gc_move_list_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_list_code
      stack_alloc_word_gen_gc_move_list_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_data_code
    stack_alloc_word_gen_gc_move_data_code_v -/
theorem stack_alloc_word_gen_gc_move_data_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_data_code
      stack_alloc_word_gen_gc_move_data_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_code
    stack_alloc_word_gen_gc_move_code_v -/
theorem stack_alloc_word_gen_gc_move_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_code
      stack_alloc_word_gen_gc_move_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_bitmaps_code
    stack_alloc_word_gen_gc_move_bitmaps_code_v -/
theorem stack_alloc_word_gen_gc_move_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_bitmaps_code
      stack_alloc_word_gen_gc_move_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gen_gc_move_bitmap_code
    stack_alloc_word_gen_gc_move_bitmap_code_v -/
theorem stack_alloc_word_gen_gc_move_bitmap_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gen_gc_move_bitmap_code
      stack_alloc_word_gen_gc_move_bitmap_code_v := by replayed

/- HOL4: (LIST_TYPE NUM --> LIST_TYPE STACKLANG_PROG_TYPE --> LIST_TYPE STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE)
    word_gc_partial_or_full stack_alloc_word_gc_partial_or_full_v -/
theorem stack_alloc_word_gc_partial_or_full_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow (LIST_TYPE STACKLANG_PROG_TYPE) (Arrow (LIST_TYPE STACKLANG_PROG_TYPE) STACKLANG_PROG_TYPE))
      word_gc_partial_or_full stack_alloc_word_gc_partial_or_full_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_roots_bitmaps_code
    stack_alloc_word_gc_move_roots_bitmaps_code_v -/
theorem stack_alloc_word_gc_move_roots_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_roots_bitmaps_code
      stack_alloc_word_gc_move_roots_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_loop_code
    stack_alloc_word_gc_move_loop_code_v -/
theorem stack_alloc_word_gc_move_loop_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_loop_code
      stack_alloc_word_gc_move_loop_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_list_code
    stack_alloc_word_gc_move_list_code_v -/
theorem stack_alloc_word_gc_move_list_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_list_code
      stack_alloc_word_gc_move_list_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_code
    stack_alloc_word_gc_move_code_v -/
theorem stack_alloc_word_gc_move_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_code
      stack_alloc_word_gc_move_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_bitmaps_code
    stack_alloc_word_gc_move_bitmaps_code_v -/
theorem stack_alloc_word_gc_move_bitmaps_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_bitmaps_code
      stack_alloc_word_gc_move_bitmaps_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_move_bitmap_code
    stack_alloc_word_gc_move_bitmap_code_v -/
theorem stack_alloc_word_gc_move_bitmap_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_move_bitmap_code
      stack_alloc_word_gc_move_bitmap_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> STACKLANG_PROG_TYPE) word_gc_code stack_alloc_word_gc_code_v -/
theorem stack_alloc_word_gc_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow DATA_TO_WORD_CONFIG_TYPE STACKLANG_PROG_TYPE) word_gc_code stack_alloc_word_gc_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) stubs stack_alloc_stubs_v -/
theorem stack_alloc_stubs_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
      stubs stack_alloc_stubs_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> LIST_TYPE NUM --> STACKLANG_PROG_TYPE) SetNewTrigger
    stack_alloc_setnewtrigger_v -/
theorem stack_alloc_setnewtrigger_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE NUM) STACKLANG_PROG_TYPE))) SetNewTrigger
      stack_alloc_setnewtrigger_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE) -->
   PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) prog_comp stack_alloc_prog_comp_v -/
theorem stack_alloc_prog_comp_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))
      (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) stack_alloc.prog_comp
      stack_alloc_prog_comp_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> NUM --> NUM) next_lab stack_alloc_next_lab_v -/
theorem stack_alloc_next_lab_v_thm :
    Arrow STACKLANG_PROG_TYPE (Arrow NUM NUM) next_lab stack_alloc_next_lab_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> STACKLANG_PROG_TYPE) memcpy_code stack_alloc_memcpy_code_v -/
theorem stack_alloc_memcpy_code_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE STACKLANG_PROG_TYPE memcpy_code stack_alloc_memcpy_code_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> DATA_TO_WORD_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) compile stack_alloc_compile_v -/
theorem stack_alloc_compile_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))))
      stack_alloc.compile stack_alloc_compile_v := by replayed

/- HOL4: (NUM --> NUM --> STACKLANG_PROG_TYPE --> PAIR_TYPE STACKLANG_PROG_TYPE NUM) comp stack_alloc_comp_v -/
theorem stack_alloc_comp_v_thm :
    Arrow NUM (Arrow NUM (Arrow STACKLANG_PROG_TYPE (PAIR_TYPE STACKLANG_PROG_TYPE NUM))) stack_alloc.comp
      stack_alloc_comp_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM --> NUM --> STACKLANG_PROG_TYPE) clear_top_inst stack_alloc_clear_top_inst_v -/
theorem stack_alloc_clear_top_inst_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) clear_top_inst stack_alloc_clear_top_inst_v := by replayed

/- HOL4: (STACKLANG_STORE_NAME_TYPE --> DISPLAYLANG_SEXP_TYPE) store_name_to_display preslang_store_name_to_display_v -/
theorem preslang_store_name_to_display_v_thm :
    Arrow STACKLANG_STORE_NAME_TYPE DISPLAYLANG_SEXP_TYPE store_name_to_display preslang_store_name_to_display_v := by replayed

/- HOL4: (STACKLANG_PROG_TYPE --> APP_LIST_TYPE STACKLANG_PROG_TYPE) stack_seqs preslang_stack_seqs_v -/
theorem preslang_stack_seqs_v_thm :
    Arrow STACKLANG_PROG_TYPE (APP_LIST_TYPE STACKLANG_PROG_TYPE) stack_seqs preslang_stack_seqs_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> STACKLANG_PROG_TYPE --> DISPLAYLANG_SEXP_TYPE) stack_prog_to_display
    preslang_stack_prog_to_display_v -/
theorem preslang_stack_prog_to_display_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow STACKLANG_PROG_TYPE DISPLAYLANG_SEXP_TYPE))
      stack_prog_to_display preslang_stack_prog_to_display_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> LIST_TYPE STACKLANG_PROG_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    stack_prog_to_display_list preslang_stack_prog_to_display_list_v -/
theorem preslang_stack_prog_to_display_list_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow (LIST_TYPE STACKLANG_PROG_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))
      stack_prog_to_display_list preslang_stack_prog_to_display_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a) --> DISPLAYLANG_SEXP_TYPE)
    stack_fun_to_display preslang_stack_fun_to_display_v -/
theorem preslang_stack_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE a)) DISPLAYLANG_SEXP_TYPE)
      stack_fun_to_display preslang_stack_fun_to_display_v := by replayed

/- HOL4: ((STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM) -->
   LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM)) --> STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM)
    $=++ misc_update_list_v -/
theorem misc_update_list_v_thm :
    Arrow (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM)))
        (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM)))
      UPDATE_LIST misc_update_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> NUM) find_name misc_tlookup_v -/
theorem misc_tlookup_v_thm : Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM) tlookup misc_tlookup_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> OPTION_TYPE NUM) oEL list_oel_v -/
theorem list_oel_v_thm : Arrow NUM (Arrow (LIST_TYPE NUM) (OPTION_TYPE NUM)) oEL list_oel_v := by replayed

/- HOL4: (NUM --> (STACKLANG_STORE_NAME_TYPE --> BOOL) --> LIST_TYPE STACKLANG_STORE_NAME_TYPE -->
   OPTION_TYPE (PAIR_TYPE NUM STACKLANG_STORE_NAME_TYPE)) INDEX_FIND list_index_find_v -/
theorem list_index_find_v_thm :
    Arrow NUM
      (Arrow (Arrow STACKLANG_STORE_NAME_TYPE BOOL)
        (Arrow (LIST_TYPE STACKLANG_STORE_NAME_TYPE) (OPTION_TYPE (PAIR_TYPE NUM STACKLANG_STORE_NAME_TYPE))))
      INDEX_FIND list_index_find_v := by replayed

/- HOL4: (((STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM) --> PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM) -->
    STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM) --> (STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM) -->
   LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM)) --> STACKLANG_STORE_NAME_TYPE --> SUM_TYPE INT NUM)
    FOLDL list_foldl_v -/
theorem list_foldl_v_thm :
    Arrow
      (Arrow (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))
        (Arrow (PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))
          (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))))
      (Arrow (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM)))
          (Arrow STACKLANG_STORE_NAME_TYPE (SUM_TYPE INT NUM))))
      FOLDL list_foldl_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) small_shift_length data_to_word_small_shift_length_v -/
theorem data_to_word_small_shift_length_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM small_shift_length data_to_word_small_shift_length_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) shift_length data_to_word_shift_length_v -/
theorem data_to_word_shift_length_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM shift_length data_to_word_shift_length_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> LIST_TYPE NUM --> INT) get_gen_size data_to_word_get_gen_size_v -/
theorem data_to_word_get_gen_size_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow (LIST_TYPE NUM) INT) get_gen_size data_to_word_get_gen_size_v := by replayed

/- HOL4: NUM InitGlobals_location bvl_to_bvi_initglobals_location_v -/
theorem bvl_to_bvi_initglobals_location_v_thm : NUM InitGlobals_location bvl_to_bvi_initglobals_location_v := by replayed

/- HOL4: NUM AllocGlobal_location bvl_to_bvi_allocglobal_location_v -/
theorem bvl_to_bvi_allocglobal_location_v_thm : NUM AllocGlobal_location bvl_to_bvi_allocglobal_location_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) --> LIST_TYPE NUM -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_stack
    backend_from_stack_v -/
theorem backend_from_stack_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
          (Arrow (LIST_TYPE NUM)
            (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))))))
      from_stack backend_from_stack_v := by replayed

/- HOL4: NUM word_num_stubs backend_common_word_num_stubs_v -/
theorem backend_common_word_num_stubs_v_thm : NUM word_num_stubs backend_common_word_num_stubs_v := by replayed

/- HOL4: NUM stack_num_stubs backend_common_stack_num_stubs_v -/
theorem backend_common_stack_num_stubs_v_thm : NUM stack_num_stubs backend_common_stack_num_stubs_v := by replayed

/- HOL4: NUM data_num_stubs backend_common_data_num_stubs_v -/
theorem backend_common_data_num_stubs_v_thm : NUM data_num_stubs backend_common_data_num_stubs_v := by replayed

end from_stackProg
