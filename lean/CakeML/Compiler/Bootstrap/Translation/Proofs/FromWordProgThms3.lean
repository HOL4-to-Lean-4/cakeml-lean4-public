import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Backend.Ag32.ExportAg32
import CakeML.Compiler.Backend.Arm7.Arm7Config
import CakeML.Compiler.Backend.Arm7.ExportArm7
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Backend.Arm8.ExportArm8
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.Export
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.Mips.ExportMips
import CakeML.Compiler.Backend.Mips.MipsConfig
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.RegAlloc.Parmove
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.Riscv.ExportRiscv
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordRemove
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.WordUnreach
import CakeML.Compiler.Backend.X64.ExportX64
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.CompilerCommon
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Parsing.LexerImpl
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BalancedMap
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
import CakeML.Prelude.Location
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
import CakeML.Prelude.RegexpCompiler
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg9
import CakeML.Replay.FromWordProofs28
import CakeML.Replay.FromWordProofs29
import CakeML.Replay.FromWordProofs30
import CakeML.Replay.FromWordProofs31
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_wordProg
open HOL
open AstProg (SHIFT_TYPE)
open MapProg (BALANCED_MAP_TYPE)
open ag32Prog (ASM_ADDR_TYPE ASM_ARITH_TYPE ASM_ASM_CONFIG_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE ASM_FP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open ag32_config (ag32_backend_config ag32_names)
open arm7_config (arm7_backend_config arm7_names)
open arm8_config (arm8_backend_config arm8_names)
open asm (addr arch_width arith asm_config binop cmp fp inst memop reg_imm)
open ast (shift)
open backend (ffinames_to_string_list from_word_0 prim_src_config)
open backend_common (metadata)
open backend_passes (any_prog any_prog_pp from_lab_all from_stack_all from_word_0_all from_word_all pp_with_title word_internal_all)
open balanced_map (balanceL balanceR balanced_map delta empty insert lookup ratio singleton size)
open clos_known (default_inline_factor default_max_body_size mk_config)
open clos_to_bvl (max_app_limit)
open compiler_common (add_tap_output comma_tokens extend_conf find_bool find_next_newline find_num find_str find_strs get_err_str get_nth_line has_help_flag has_version_flag is_error_msg locs_to_string parse_bool parse_bvl_conf parse_clos_conf parse_data_conf parse_gc parse_lab_conf parse_num parse_num_list parse_nums parse_stack_conf parse_tap_conf parse_target parse_wtw_conf print_option safe_substring)
open data_to_word (gc_kind max_heap_limit)
open displayLang (sExp)
open explorerProg (BACKEND_COMMON_METADATA_TYPE DISPLAYLANG_SEXP_TYPE)
open export_ag32 (ag32_export)
open export_arm7 (arm7_export)
open export_arm8 (arm8_code_buffer arm8_export)
open export_mips (mips_export)
open export_riscv (riscv_export)
open export_x64 (windows_ffi_asm x64_export)
open ffi (ffiname)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE FFI_FFINAME_TYPE LABLANG_SEC_TYPE LAB_TO_TARGET_CONFIG_TYPE ML_MONADBASE_EXC_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
open from_stackProg (STACKLANG_PROG_TYPE STACKLANG_STORE_NAME_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open labLang (Section_metadata Section_num sec)
open lexer_impl (num_from_dec_string_alt num_from_hex_string_alt unhex_alt)
open location (locs)
open mips_config (mips_backend_config mips_names)
open misc (SmartAppend app_list max3)
open ml_monadBase (exc)
open ml_translator (Arrow BOOL CHAR EqualityType INT LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE VECTOR_TYPE WORD)
open mlstring (mlstring)
open parmove (fstep parmove pmov)
open presLang (default_tap_config lab_to_strs num_sets_to_display stack_to_strs tap_config word_exp_to_display word_exp_to_display_list word_fun_to_display word_prog_to_display word_prog_to_display_handler word_prog_to_display_list word_prog_to_display_ret word_seqs word_to_strs ws_to_display)
open reg_alloc (check_clash_tree check_col check_partial_col clash_tree is_alloc_var state_exn)
open reg_allocProg (REG_ALLOC_CLASH_TREE_TYPE REG_ALLOC_STATE_EXN_TYPE)
open regexp_compiler (vector)
open riscv_config (riscv_backend_config riscv_names)
open semanticPrimitives (v)
open sptree (filter_v inter list_insert mapi mapi0)
open stackLang (store_name)
open std_prelude (APP_LIST_TYPE OPTION_TYPE ORDERING_TYPE SUM_TYPE)
open wordLang (cutsets_max every_name every_stack_var every_var_imm every_var_inst exp exp_to_addr max_var max_var_exp max_var_inst raise_stub_location store_consts_stub_location)
open word_alloc (add1_lhs_const add1_lhs_mem add1_lhs_reg add1_rhs_mem add1_rhs_reg add_call apply_colour apply_colour_exp apply_colour_imm apply_colour_inst apply_nummap_key apply_nummaps_key big_union canonize_moves canonize_moves_aux even_list every_even_colour fake_move fake_moves fix_inconsistencies force_rename full_ssa_cc_trans get_clash_tree get_coalescecost get_delta_inst get_forced get_heu get_heu_inst get_heuristics get_live get_live_exp get_live_inst get_prefs get_reads_exp get_spillcost get_stack_only get_stack_only_aux heu_max heu_max_all heu_merge_call limit_var list_next_var_rename list_next_var_rename_move loop_setup merge_stack_only merge_stack_sets mk_prio next_var_rename numset_list_insert option_lookup oracle_colour_ok priority remove_dead remove_dead_inst remove_dead_prog remove_temp_stack select_reg_alloc setup_ssa ssa_cc_trans ssa_cc_trans_exp ssa_cc_trans_inst ssa_reconcile total_colour word_alloc)
open word_copy (copy_prop copy_prop_inst copy_prop_move copy_prop_prog copy_prop_share copy_state empty_eq lookup_eq lookup_eq_imm lookup_store_eq merge_eqs remove_eq remove_eqs set_eq set_store_eq)
open word_cse (OpCurrHeapToNumList add_to_data add_to_data_aux add_to_data_const add_to_load_aux arithOpToNum arithReads arithToNumList arithWrites bm_inter_eq bm_inter_eq_acc can_mem_arith canonicalArith canonicalImmReg' canonicalMoveRegs canonicalRegs canonicalRegs' dest_Var empty_data firstRegOfArith fpToNumList fpWrites instToNumList intToNum invalidate_data invalidate_regs is_store keep_data knowledge listCmp loadToNumList map_insert memOpToNum merge_data regImmToNumList register_read register_reads shiftToNum word_common_subexp_elim word_cse word_cseInst)
open word_inst (convert_sub flatten_exp inst_select inst_select_exp is_Lookup_CurrHeap is_const op_consts optimize_consts pull_exp pull_ops reduce_const rm_const three_to_two_reg three_to_two_reg_prog)
open word_remove (remove_must_terminate)
open word_simp (Seq_assoc SmartSeq all_names cmp_symmetric compile_exp const_fp const_fp_exp const_fp_if_args const_fp_inst_cs const_fp_loop const_fp_move_cs dest_If dest_Raise_num dest_Seq drop_consts get_var_imm_cs int_cmp int_op int_sh int_signed int_unsigned is_gc_const is_simple push_out_if push_out_if_aux rewrite_duplicate_if_max_reassoc simp_duplicate_if strip_const try_if_hoist1 try_if_hoist2)
open word_to_stack (PopHandler PushHandler SeqStackFree StackArgs StackHandlerArgs bits_to_word call_dest chunk_to_bitmap chunk_to_bits comp compile_prog compile_word_to_stack const_words_to_bitmap copy_ret copy_ret_aux format_var handler_slots insert_bitmap num_stack_ret perf_call_prefix perf_call_suffix perf_rbp perf_rsp raise_stub skip_free stack_arg_count stack_free stack_move store_consts_stub wInst wLive wMove wMoveAux wMoveSingle wReg1 wReg2 wRegWrite1 wRegWrite2 wShareInst wStackLoad word_list write_bitmap)
open word_to_word (next_n_oracle)
open word_unreach (Seq_assoc_right SimpSeq dest_Seq_Move remove_unreach)
open x64_config (x64_backend_config x64_names)

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) --> LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) export_funcs export_arm8_export_funcs_v -/
theorem export_arm8_export_funcs_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))
      (Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) export_arm8.export_funcs export_arm8_export_funcs_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   APP_LIST_TYPE STRING_TYPE) export_func export_arm8_export_func_v -/
theorem export_arm8_export_func_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) (APP_LIST_TYPE STRING_TYPE))
      export_arm8.export_func export_arm8_export_func_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
   APP_LIST_TYPE STRING_TYPE) arm8_export export_arm8_arm8_export_v -/
theorem export_arm8_arm8_export_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)))))))
      arm8_export export_arm8_arm8_export_v := by replayed

/- HOL4: LIST_TYPE STRING_TYPE arm8_code_buffer export_arm8_arm8_code_buffer_v -/
theorem export_arm8_arm8_code_buffer_v_thm :
    LIST_TYPE STRING_TYPE arm8_code_buffer export_arm8_arm8_code_buffer_v := by replayed

/- HOL4: (BOOL --> BOOL --> APP_LIST_TYPE STRING_TYPE) startup export_arm7_startup_v -/
theorem export_arm7_startup_v_thm :
    Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)) export_arm7.startup export_arm7_startup_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) ffi_asm export_arm7_ffi_asm_v -/
theorem export_arm7_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) export_arm7.ffi_asm export_arm7_ffi_asm_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) --> LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) export_funcs export_arm7_export_funcs_v -/
theorem export_arm7_export_funcs_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))
      (Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) export_arm7.export_funcs export_arm7_export_funcs_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   APP_LIST_TYPE STRING_TYPE) export_func export_arm7_export_func_v -/
theorem export_arm7_export_func_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) (APP_LIST_TYPE STRING_TYPE))
      export_arm7.export_func export_arm7_export_func_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
   APP_LIST_TYPE STRING_TYPE) arm7_export export_arm7_arm7_export_v -/
theorem export_arm7_arm7_export_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)))))))
      arm7_export export_arm7_arm7_export_v := by replayed

/- HOL4: VECTOR_TYPE STRING_TYPE all_bytes export_all_bytes_v -/
theorem export_all_bytes_v_thm : VECTOR_TYPE STRING_TYPE «export».all_bytes export_all_bytes_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> a --> b --> c --> APP_LIST_TYPE STRING_TYPE) ag32_export
    export_ag32_ag32_export_v -/
theorem export_ag32_ag32_export_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow a (Arrow b (Arrow c (APP_LIST_TYPE STRING_TYPE)))))))
      ag32_export export_ag32_ag32_export_v := by replayed

/- HOL4: (NUM --> DATA_TO_WORD_CONFIG_TYPE --> NUM) max_heap_limit data_to_word_max_heap_limit_v -/
theorem data_to_word_max_heap_limit_v_thm :
    Arrow NUM (Arrow DATA_TO_WORD_CONFIG_TYPE NUM) max_heap_limit data_to_word_max_heap_limit_v := by replayed

/- HOL4: (STRING_TYPE --> NUM --> NUM --> STRING_TYPE) safe_substring compiler_common_safe_substring_v -/
theorem compiler_common_safe_substring_v_thm :
    Arrow STRING_TYPE (Arrow NUM (Arrow NUM STRING_TYPE)) safe_substring compiler_common_safe_substring_v := by replayed

/- HOL4: (STRING_TYPE --> OPTION_TYPE STRING_TYPE --> STRING_TYPE) print_option compiler_common_print_option_v -/
theorem compiler_common_print_option_v_thm :
    Arrow STRING_TYPE (Arrow (OPTION_TYPE STRING_TYPE) STRING_TYPE) print_option compiler_common_print_option_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> WORD_TO_WORD_CONFIG_TYPE --> SUM_TYPE WORD_TO_WORD_CONFIG_TYPE STRING_TYPE) parse_wtw_conf
    compiler_common_parse_wtw_conf_v -/
theorem compiler_common_parse_wtw_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow WORD_TO_WORD_CONFIG_TYPE (SUM_TYPE WORD_TO_WORD_CONFIG_TYPE STRING_TYPE))
      parse_wtw_conf compiler_common_parse_wtw_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE -->
   SUM_TYPE
     (PAIR_TYPE BACKEND_CONFIG_TYPE
        (PAIR_TYPE
           (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
            LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
            APP_LIST_TYPE STRING_TYPE) ASM_ASM_CONFIG_TYPE)) STRING_TYPE) parse_target compiler_common_parse_target_v -/
theorem compiler_common_parse_target_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (SUM_TYPE
        (PAIR_TYPE BACKEND_CONFIG_TYPE
          (PAIR_TYPE
            (Arrow (LIST_TYPE STRING_TYPE)
              (Arrow (LIST_TYPE WORD)
                (Arrow (LIST_TYPE NUM)
                  (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
                    (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE))))))))
            ASM_ASM_CONFIG_TYPE))
        STRING_TYPE)
      parse_target compiler_common_parse_target_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> b --> SUM_TYPE PRESLANG_TAP_CONFIG_TYPE a) parse_tap_conf compiler_common_parse_tap_conf_v -/
theorem compiler_common_parse_tap_conf_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow b (SUM_TYPE PRESLANG_TAP_CONFIG_TYPE a)) parse_tap_conf
      compiler_common_parse_tap_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> STACK_TO_LAB_CONFIG_TYPE --> SUM_TYPE STACK_TO_LAB_CONFIG_TYPE STRING_TYPE)
    parse_stack_conf compiler_common_parse_stack_conf_v -/
theorem compiler_common_parse_stack_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow STACK_TO_LAB_CONFIG_TYPE (SUM_TYPE STACK_TO_LAB_CONFIG_TYPE STRING_TYPE))
      parse_stack_conf compiler_common_parse_stack_conf_v := by replayed

/- HOL4: (STRING_TYPE --> SUM_TYPE (LIST_TYPE NUM) STRING_TYPE) parse_nums compiler_common_parse_nums_v -/
theorem compiler_common_parse_nums_v_thm :
    Arrow STRING_TYPE (SUM_TYPE (LIST_TYPE NUM) STRING_TYPE) parse_nums compiler_common_parse_nums_v := by replayed

/- HOL4: (STRING_TYPE --> OPTION_TYPE NUM) parse_num compiler_common_parse_num_v -/
theorem compiler_common_parse_num_v_thm :
    Arrow STRING_TYPE (OPTION_TYPE NUM) parse_num compiler_common_parse_num_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SUM_TYPE (LIST_TYPE NUM) STRING_TYPE) parse_num_list compiler_common_parse_num_list_v -/
theorem compiler_common_parse_num_list_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (SUM_TYPE (LIST_TYPE NUM) STRING_TYPE) parse_num_list compiler_common_parse_num_list_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LAB_TO_TARGET_CONFIG_TYPE --> SUM_TYPE LAB_TO_TARGET_CONFIG_TYPE STRING_TYPE)
    parse_lab_conf compiler_common_parse_lab_conf_v -/
theorem compiler_common_parse_lab_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow LAB_TO_TARGET_CONFIG_TYPE (SUM_TYPE LAB_TO_TARGET_CONFIG_TYPE STRING_TYPE))
      parse_lab_conf compiler_common_parse_lab_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> DATA_TO_WORD_GC_KIND_TYPE --> SUM_TYPE DATA_TO_WORD_GC_KIND_TYPE STRING_TYPE) parse_gc
    compiler_common_parse_gc_v -/
theorem compiler_common_parse_gc_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow DATA_TO_WORD_GC_KIND_TYPE (SUM_TYPE DATA_TO_WORD_GC_KIND_TYPE STRING_TYPE))
      parse_gc compiler_common_parse_gc_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> SUM_TYPE DATA_TO_WORD_CONFIG_TYPE STRING_TYPE) parse_data_conf
    compiler_common_parse_data_conf_v -/
theorem compiler_common_parse_data_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow DATA_TO_WORD_CONFIG_TYPE (SUM_TYPE DATA_TO_WORD_CONFIG_TYPE STRING_TYPE))
      parse_data_conf compiler_common_parse_data_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> CLOS_TO_BVL_CONFIG_TYPE --> SUM_TYPE CLOS_TO_BVL_CONFIG_TYPE STRING_TYPE) parse_clos_conf
    compiler_common_parse_clos_conf_v -/
theorem compiler_common_parse_clos_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow CLOS_TO_BVL_CONFIG_TYPE (SUM_TYPE CLOS_TO_BVL_CONFIG_TYPE STRING_TYPE))
      parse_clos_conf compiler_common_parse_clos_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> BVL_TO_BVI_CONFIG_TYPE --> SUM_TYPE BVL_TO_BVI_CONFIG_TYPE STRING_TYPE) parse_bvl_conf
    compiler_common_parse_bvl_conf_v -/
theorem compiler_common_parse_bvl_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow BVL_TO_BVI_CONFIG_TYPE (SUM_TYPE BVL_TO_BVI_CONFIG_TYPE STRING_TYPE))
      parse_bvl_conf compiler_common_parse_bvl_conf_v := by replayed

/- HOL4: (STRING_TYPE --> OPTION_TYPE BOOL) parse_bool compiler_common_parse_bool_v -/
theorem compiler_common_parse_bool_v_thm :
    Arrow STRING_TYPE (OPTION_TYPE BOOL) parse_bool compiler_common_parse_bool_v := by replayed

/- HOL4: (STRING_TYPE --> OPTION_TYPE LOCATION_LOCS_TYPE --> STRING_TYPE) locs_to_string compiler_common_locs_to_string_v -/
theorem compiler_common_locs_to_string_v_thm :
    Arrow STRING_TYPE (Arrow (OPTION_TYPE LOCATION_LOCS_TYPE) STRING_TYPE) locs_to_string compiler_common_locs_to_string_v := by replayed

/- HOL4: (STRING_TYPE --> BOOL) is_error_msg compiler_common_is_error_msg_v -/
theorem compiler_common_is_error_msg_v_thm :
    Arrow STRING_TYPE BOOL is_error_msg compiler_common_is_error_msg_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> BOOL) has_version_flag compiler_common_has_version_flag_v -/
theorem compiler_common_has_version_flag_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) BOOL has_version_flag compiler_common_has_version_flag_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> BOOL) has_help_flag compiler_common_has_help_flag_v -/
theorem compiler_common_has_help_flag_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) BOOL has_help_flag compiler_common_has_help_flag_v := by replayed

/- HOL4: (NUM --> STRING_TYPE --> NUM --> STRING_TYPE) get_nth_line compiler_common_get_nth_line_v -/
theorem compiler_common_get_nth_line_v_thm :
    Arrow NUM (Arrow STRING_TYPE (Arrow NUM STRING_TYPE)) get_nth_line compiler_common_get_nth_line_v := by replayed

/- HOL4: (SUM_TYPE a STRING_TYPE --> STRING_TYPE) get_err_str compiler_common_get_err_str_v -/
theorem compiler_common_get_err_str_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SUM_TYPE a STRING_TYPE) STRING_TYPE get_err_str compiler_common_get_err_str_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE STRING_TYPE --> LIST_TYPE STRING_TYPE) find_strs compiler_common_find_strs_v -/
theorem compiler_common_find_strs_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE)) find_strs compiler_common_find_strs_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE STRING_TYPE --> OPTION_TYPE STRING_TYPE) find_str compiler_common_find_str_v -/
theorem compiler_common_find_str_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE STRING_TYPE) (OPTION_TYPE STRING_TYPE)) find_str compiler_common_find_str_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE STRING_TYPE --> NUM --> SUM_TYPE NUM STRING_TYPE) find_num compiler_common_find_num_v -/
theorem compiler_common_find_num_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE STRING_TYPE) (Arrow NUM (SUM_TYPE NUM STRING_TYPE))) find_num
      compiler_common_find_num_v := by replayed

/- HOL4: (NUM --> STRING_TYPE --> NUM) find_next_newline compiler_common_find_next_newline_v -/
theorem compiler_common_find_next_newline_v_thm :
    Arrow NUM (Arrow STRING_TYPE NUM) find_next_newline compiler_common_find_next_newline_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE STRING_TYPE --> BOOL --> SUM_TYPE BOOL STRING_TYPE) find_bool compiler_common_find_bool_v -/
theorem compiler_common_find_bool_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (SUM_TYPE BOOL STRING_TYPE))) find_bool
      compiler_common_find_bool_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> BACKEND_CONFIG_TYPE --> SUM_TYPE BACKEND_CONFIG_TYPE STRING_TYPE) extend_conf
    compiler_common_extend_conf_v -/
theorem compiler_common_extend_conf_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow BACKEND_CONFIG_TYPE (SUM_TYPE BACKEND_CONFIG_TYPE STRING_TYPE)) extend_conf
      compiler_common_extend_conf_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE CHAR --> LIST_TYPE CHAR --> LIST_TYPE STRING_TYPE) comma_tokens
    compiler_common_comma_tokens_v -/
theorem compiler_common_comma_tokens_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) (LIST_TYPE STRING_TYPE))) comma_tokens
      compiler_common_comma_tokens_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) add_tap_output
    compiler_common_add_tap_output_v -/
theorem compiler_common_add_tap_output_v_thm :
    Arrow (APP_LIST_TYPE STRING_TYPE) (Arrow (APP_LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) add_tap_output
      compiler_common_add_tap_output_v := by replayed

/- HOL4: NUM max_app_limit clos_to_bvl_max_app_limit_v -/
theorem clos_to_bvl_max_app_limit_v_thm : NUM max_app_limit clos_to_bvl_max_app_limit_v := by replayed

/- HOL4: (NUM --> NUM --> CLOS_KNOWN_CONFIG_TYPE) mk_config clos_known_mk_config_v -/
theorem clos_known_mk_config_v_thm :
    Arrow NUM (Arrow NUM CLOS_KNOWN_CONFIG_TYPE) mk_config clos_known_mk_config_v := by replayed

/- HOL4: (NUM --> NUM --> NUM) default_max_body_size clos_known_default_max_body_size_v -/
theorem clos_known_default_max_body_size_v_thm :
    Arrow NUM (Arrow NUM NUM) default_max_body_size clos_known_default_max_body_size_v := by replayed

/- HOL4: NUM default_inline_factor clos_known_default_inline_factor_v -/
theorem clos_known_default_inline_factor_v_thm :
    NUM default_inline_factor clos_known_default_inline_factor_v := by replayed

/- HOL4: (BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> NUM) size balanced_map_size_v -/
theorem balanced_map_size_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) NUM size balanced_map_size_v := by replayed

/- HOL4: (LIST_TYPE NUM --> a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a) singleton balanced_map_singleton_v -/
theorem balanced_map_singleton_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE NUM) (Arrow a (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)) balanced_map.singleton balanced_map_singleton_v := by replayed

/- HOL4: NUM ratio balanced_map_ratio_v -/
theorem balanced_map_ratio_v_thm : NUM ratio balanced_map_ratio_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM --> ORDERING_TYPE) --> LIST_TYPE NUM --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a -->
   OPTION_TYPE a) lookup balanced_map_lookup_v -/
theorem balanced_map_lookup_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) ORDERING_TYPE))
      (Arrow (LIST_TYPE NUM) (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (OPTION_TYPE a))) lookup balanced_map_lookup_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM --> ORDERING_TYPE) --> LIST_TYPE NUM --> a -->
   BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a) insert balanced_map_insert_v -/
theorem balanced_map_insert_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) ORDERING_TYPE))
      (Arrow (LIST_TYPE NUM)
        (Arrow a (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (BALANCED_MAP_TYPE (LIST_TYPE NUM) a))))
      balanced_map.insert balanced_map_insert_v := by replayed

/- HOL4: BALANCED_MAP_TYPE (LIST_TYPE NUM) a empty balanced_map_empty_v -/
theorem balanced_map_empty_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    BALANCED_MAP_TYPE (LIST_TYPE NUM) a empty balanced_map_empty_v := by replayed

/- HOL4: NUM delta balanced_map_delta_v -/
theorem balanced_map_delta_v_thm : NUM delta balanced_map_delta_v := by replayed

/- HOL4: (LIST_TYPE NUM --> a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a -->
   BALANCED_MAP_TYPE (LIST_TYPE NUM) a) balanceR balanced_map_balancer_v -/
theorem balanced_map_balancer_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE NUM)
      (Arrow a
        (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
          (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (BALANCED_MAP_TYPE (LIST_TYPE NUM) a))))
      balanceR balanced_map_balancer_v := by replayed

/- HOL4: (LIST_TYPE NUM --> a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a -->
   BALANCED_MAP_TYPE (LIST_TYPE NUM) a) balanceL balanced_map_balancel_v -/
theorem balanced_map_balancel_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE NUM)
      (Arrow a
        (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
          (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (BALANCED_MAP_TYPE (LIST_TYPE NUM) a))))
      balanceL balanced_map_balancel_v := by replayed

/- HOL4: SOURCE_TO_FLAT_CONFIG_TYPE prim_src_config backend_prim_src_config_v -/
theorem backend_prim_src_config_v_thm : SOURCE_TO_FLAT_CONFIG_TYPE prim_src_config backend_prim_src_config_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
     (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))) word_internal_all
    backend_passes_word_internal_all_v -/
theorem backend_passes_word_internal_all_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
            (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE)))))
      word_internal_all backend_passes_word_internal_all_v := by replayed

/- HOL4: ((a --> APP_LIST_TYPE STRING_TYPE) --> PAIR_TYPE STRING_TYPE a --> APP_LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) pp_with_title backend_passes_pp_with_title_v -/
theorem backend_passes_pp_with_title_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a (APP_LIST_TYPE STRING_TYPE))
      (Arrow (PAIR_TYPE STRING_TYPE a) (Arrow (APP_LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE))) pp_with_title
      backend_passes_pp_with_title_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE) --> ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
     (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))) from_word_all
    backend_passes_from_word_all_v -/
theorem backend_passes_from_word_all_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow BACKEND_CONFIG_TYPE
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
              (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))))
      from_word_all backend_passes_from_word_all_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE) --> ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
     (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))) from_word_0_all
    backend_passes_from_word_0_all_v -/
theorem backend_passes_from_word_0_all_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow BACKEND_CONFIG_TYPE
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
              (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))))
      from_word_0_all backend_passes_from_word_0_all_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE) --> ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) --> LIST_TYPE NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
     (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))) from_stack_all
    backend_passes_from_stack_all_v -/
theorem backend_passes_from_stack_all_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow BACKEND_CONFIG_TYPE
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
            (Arrow (LIST_TYPE NUM)
              (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
                (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))))))))
      from_stack_all backend_passes_from_stack_all_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE) --> ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
     (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))) from_lab_all
    backend_passes_from_lab_all_v -/
theorem backend_passes_from_lab_all_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow BACKEND_CONFIG_TYPE
          (Arrow (LIST_TYPE LABLANG_SEC_TYPE)
            (Arrow (LIST_TYPE NUM)
              (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
                (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))))))))
      from_lab_all backend_passes_from_lab_all_v := by replayed

/- HOL4: (BACKEND_PASSES_ANY_PROG_TYPE --> APP_LIST_TYPE STRING_TYPE) any_prog_pp backend_passes_any_prog_pp_v -/
theorem backend_passes_any_prog_pp_v_thm :
    Arrow BACKEND_PASSES_ANY_PROG_TYPE (APP_LIST_TYPE STRING_TYPE) any_prog_pp backend_passes_any_prog_pp_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_word
    backend_from_word_v -/
theorem backend_from_word_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      backend.from_word backend_from_word_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_word_0
    backend_from_word_0_v -/
theorem backend_from_word_0_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_word_0 backend_from_word_0_v := by replayed

/- HOL4: (LIST_TYPE FFI_FFINAME_TYPE --> LIST_TYPE STRING_TYPE) ffinames_to_string_list backend_ffinames_to_string_list_v -/
theorem backend_ffinames_to_string_list_v_thm :
    Arrow (LIST_TYPE FFI_FFINAME_TYPE) (LIST_TYPE STRING_TYPE) ffinames_to_string_list backend_ffinames_to_string_list_v := by replayed

/- HOL4: SPTREE_SPT_TYPE NUM arm8_names arm8_config_arm8_names_v -/
theorem arm8_config_arm8_names_v_thm : SPTREE_SPT_TYPE NUM arm8_names arm8_config_arm8_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE arm8_backend_config arm8_config_arm8_backend_config_v -/
theorem arm8_config_arm8_backend_config_v_thm :
    BACKEND_CONFIG_TYPE arm8_backend_config arm8_config_arm8_backend_config_v := by replayed

/- HOL4: SPTREE_SPT_TYPE NUM arm7_names arm7_config_arm7_names_v -/
theorem arm7_config_arm7_names_v_thm : SPTREE_SPT_TYPE NUM arm7_names arm7_config_arm7_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE arm7_backend_config arm7_config_arm7_backend_config_v -/
theorem arm7_config_arm7_backend_config_v_thm :
    BACKEND_CONFIG_TYPE arm7_backend_config arm7_config_arm7_backend_config_v := by replayed

/- HOL4: (NUM --> NUM) DIV2 arithmetic_div2_v -/
theorem arithmetic_div2_v_thm : Arrow NUM NUM DIV2 arithmetic_div2_v := by replayed

/- HOL4: SPTREE_SPT_TYPE NUM ag32_names ag32_config_ag32_names_v -/
theorem ag32_config_ag32_names_v_thm : SPTREE_SPT_TYPE NUM ag32_names ag32_config_ag32_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE ag32_backend_config ag32_config_ag32_backend_config_v -/
theorem ag32_config_ag32_backend_config_v_thm :
    BACKEND_CONFIG_TYPE ag32_backend_config ag32_config_ag32_backend_config_v := by replayed

end from_wordProg
