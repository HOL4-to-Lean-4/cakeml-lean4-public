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

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> SPTREE_SPT_TYPE NUM --> NUM -->
   LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) -->
   PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) ssa_cc_trans word_alloc_ssa_cc_trans_v -/
theorem word_alloc_ssa_cc_trans_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE
        (Arrow (SPTREE_SPT_TYPE NUM)
          (Arrow NUM
            (Arrow
              (LIST_TYPE
                (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
              (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))))))
      ssa_cc_trans word_alloc_ssa_cc_trans_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> SPTREE_SPT_TYPE NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) ssa_cc_trans_inst word_alloc_ssa_cc_trans_inst_v -/
theorem word_alloc_ssa_cc_trans_inst_v_thm :
    Arrow NUM
      (Arrow ASM_INST_TYPE
        (Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)))))
      ssa_cc_trans_inst word_alloc_ssa_cc_trans_inst_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) ssa_cc_trans_exp word_alloc_ssa_cc_trans_exp_v -/
theorem word_alloc_ssa_cc_trans_exp_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow WORDLANG_EXP_TYPE WORDLANG_EXP_TYPE) ssa_cc_trans_exp word_alloc_ssa_cc_trans_exp_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
    setup_ssa word_alloc_setup_ssa_v -/
theorem word_alloc_setup_ssa_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow NUM (Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)))))
      setup_ssa word_alloc_setup_ssa_v := by replayed

/- HOL4: (NUM --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) -->
   REG_ALLOC_CLASH_TREE_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) --> SPTREE_SPT_TYPE UNIT_TYPE -->
   ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE) select_reg_alloc word_alloc_select_reg_alloc_v -/
theorem word_alloc_select_reg_alloc_v_thm :
    Arrow NUM
      (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM))
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
            (Arrow REG_ALLOC_CLASH_TREE_TYPE
              (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
                (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
                  (ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE)))))))
      select_reg_alloc word_alloc_select_reg_alloc_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) remove_temp_stack word_alloc_remove_temp_stack_v -/
theorem word_alloc_remove_temp_stack_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
      remove_temp_stack word_alloc_remove_temp_stack_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> LIST_TYPE STACKLANG_STORE_NAME_TYPE -->
   LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) -->
   PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE STACKLANG_STORE_NAME_TYPE)))
    remove_dead word_alloc_remove_dead_v -/
theorem word_alloc_remove_dead_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE
        (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
          (Arrow (LIST_TYPE STACKLANG_STORE_NAME_TYPE)
            (Arrow (LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
              (PAIR_TYPE WORDLANG_PROG_TYPE
                (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE STACKLANG_STORE_NAME_TYPE)))))))
      remove_dead word_alloc_remove_dead_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) remove_dead_prog word_alloc_remove_dead_prog_v -/
theorem word_alloc_remove_dead_prog_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) remove_dead_prog word_alloc_remove_dead_prog_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> BOOL) remove_dead_inst word_alloc_remove_dead_inst_v -/
theorem word_alloc_remove_dead_inst_v_thm :
    Arrow NUM (Arrow ASM_INST_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) BOOL)) remove_dead_inst
      word_alloc_remove_dead_inst_v := by replayed

/- HOL4: (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE) --> BOOL --> NUM) priority word_alloc_priority_v -/
theorem word_alloc_priority_v_thm :
    Arrow (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE)) (Arrow BOOL NUM) (fun a a_1 => priority a (decide a_1))
      word_alloc_priority_v := by replayed

/- HOL4: (NUM --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> REG_ALLOC_CLASH_TREE_TYPE --> WORDLANG_PROG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM NUM) --> OPTION_TYPE WORDLANG_PROG_TYPE) oracle_colour_ok word_alloc_oracle_colour_ok_v -/
theorem word_alloc_oracle_colour_ok_v_thm :
    Arrow NUM
      (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM))
        (Arrow REG_ALLOC_CLASH_TREE_TYPE
          (Arrow WORDLANG_PROG_TYPE (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (OPTION_TYPE WORDLANG_PROG_TYPE)))))
      oracle_colour_ok word_alloc_oracle_colour_ok_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> NUM) option_lookup word_alloc_option_lookup_v -/
theorem word_alloc_option_lookup_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM) option_lookup word_alloc_option_lookup_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) numset_list_insert
    word_alloc_numset_list_insert_v -/
theorem word_alloc_numset_list_insert_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) numset_list_insert
      word_alloc_numset_list_insert_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE NUM --> NUM --> PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) next_var_rename
    word_alloc_next_var_rename_v -/
theorem word_alloc_next_var_rename_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))))
      next_var_rename word_alloc_next_var_rename_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE)) mk_prio
    word_alloc_mk_prio_v -/
theorem word_alloc_mk_prio_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE))) mk_prio
      word_alloc_mk_prio_v := by replayed

/- HOL4: (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) merge_stack_sets word_alloc_merge_stack_sets_v -/
theorem word_alloc_merge_stack_sets_v_thm :
    Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
          (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
      merge_stack_sets word_alloc_merge_stack_sets_v := by replayed

/- HOL4: (PAIR_TYPE NUM NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) merge_stack_only word_alloc_merge_stack_only_v -/
theorem word_alloc_merge_stack_only_v_thm :
    Arrow (PAIR_TYPE NUM NUM)
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
      merge_stack_only word_alloc_merge_stack_only_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM --> NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM))
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)))))
    merge_moves word_alloc_merge_moves_v -/
theorem word_alloc_merge_moves_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow (SPTREE_SPT_TYPE NUM)
        (Arrow (SPTREE_SPT_TYPE NUM)
          (Arrow NUM
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM))
              (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM))
                (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM))))))))
      word_alloc.merge_moves word_alloc_merge_moves_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) loop_setup word_alloc_loop_setup_v -/
theorem word_alloc_loop_setup_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
        (Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)))))
      loop_setup word_alloc_loop_setup_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE NUM --> NUM --> PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
    list_next_var_rename word_alloc_list_next_var_rename_v -/
theorem word_alloc_list_next_var_rename_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))))
      list_next_var_rename word_alloc_list_next_var_rename_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> LIST_TYPE NUM --> PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
    list_next_var_rename_move word_alloc_list_next_var_rename_move_v -/
theorem word_alloc_list_next_var_rename_move_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM)
      (Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))))
      list_next_var_rename_move word_alloc_list_next_var_rename_move_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> NUM) limit_var word_alloc_limit_var_v -/
theorem word_alloc_limit_var_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE NUM) limit_var word_alloc_limit_var_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) heu_merge_call
    word_alloc_heu_merge_call_v -/
theorem word_alloc_heu_merge_call_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) heu_merge_call
      word_alloc_heu_merge_call_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) heu_max word_alloc_heu_max_v -/
theorem word_alloc_heu_max_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
        (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
      heu_max word_alloc_heu_max_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) heu_max_all
    word_alloc_heu_max_all_v -/
theorem word_alloc_heu_max_all_v_thm :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      heu_max_all word_alloc_heu_max_all_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) get_stack_only word_alloc_get_stack_only_v -/
theorem word_alloc_get_stack_only_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) get_stack_only word_alloc_get_stack_only_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> WORDLANG_PROG_TYPE -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) get_stack_only_aux word_alloc_get_stack_only_aux_v -/
theorem word_alloc_get_stack_only_aux_v_thm :
    Arrow NUM
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (Arrow WORDLANG_PROG_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
      get_stack_only_aux word_alloc_get_stack_only_aux_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) --> BOOL --> NUM) get_spillcost
    word_alloc_get_spillcost_v -/
theorem word_alloc_get_spillcost_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (Arrow BOOL NUM) get_spillcost
      word_alloc_get_spillcost_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> LIST_TYPE NUM) get_reads_exp word_alloc_get_reads_exp_v -/
theorem word_alloc_get_reads_exp_v_thm :
    Arrow WORDLANG_EXP_TYPE (LIST_TYPE NUM) get_reads_exp word_alloc_get_reads_exp_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) get_prefs word_alloc_get_prefs_v -/
theorem word_alloc_get_prefs_v_thm :
    Arrow WORDLANG_PROG_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) get_prefs
      word_alloc_get_prefs_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE -->
   LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) --> SPTREE_SPT_TYPE UNIT_TYPE) get_live
    word_alloc_get_live_v -/
theorem word_alloc_get_live_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE
        (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
          (Arrow (LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
            (SPTREE_SPT_TYPE UNIT_TYPE))))
      get_live word_alloc_get_live_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) get_live_inst
    word_alloc_get_live_inst_v -/
theorem word_alloc_get_live_inst_v_thm :
    Arrow NUM (Arrow ASM_INST_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) get_live_inst
      word_alloc_get_live_inst_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) get_live_exp word_alloc_get_live_exp_v -/
theorem word_alloc_get_live_exp_v_thm :
    Arrow WORDLANG_EXP_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) get_live_exp word_alloc_get_live_exp_v := by replayed

/- HOL4: (NUM --> NUM --> WORDLANG_PROG_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) get_heuristics
    word_alloc_get_heuristics_v -/
theorem word_alloc_get_heuristics_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow WORDLANG_PROG_TYPE
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))))
      get_heuristics word_alloc_get_heuristics_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
     (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
     (SPTREE_SPT_TYPE UNIT_TYPE)) get_heu word_alloc_get_heu_v -/
theorem word_alloc_get_heu_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE
        (Arrow
          (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
            (SPTREE_SPT_TYPE UNIT_TYPE))
          (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
            (SPTREE_SPT_TYPE UNIT_TYPE))))
      get_heu word_alloc_get_heu_v := by replayed

/- HOL4: (ASM_INST_TYPE --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) get_heu_inst
    word_alloc_get_heu_inst_v -/
theorem word_alloc_get_heu_inst_v_thm :
    Arrow ASM_INST_TYPE
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      get_heu_inst word_alloc_get_heu_inst_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> WORDLANG_PROG_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) --> LIST_TYPE (PAIR_TYPE NUM NUM))
    get_forced word_alloc_get_forced_v -/
theorem word_alloc_get_forced_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow WORDLANG_PROG_TYPE (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (LIST_TYPE (PAIR_TYPE NUM NUM)))) get_forced
      word_alloc_get_forced_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> REG_ALLOC_CLASH_TREE_TYPE) get_delta_inst word_alloc_get_delta_inst_v -/
theorem word_alloc_get_delta_inst_v_thm :
    Arrow NUM (Arrow ASM_INST_TYPE REG_ALLOC_CLASH_TREE_TYPE) get_delta_inst word_alloc_get_delta_inst_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
    get_coalescecost word_alloc_get_coalescecost_v -/
theorem word_alloc_get_coalescecost_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) get_coalescecost
      word_alloc_get_coalescecost_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) -->
   REG_ALLOC_CLASH_TREE_TYPE) get_clash_tree word_alloc_get_clash_tree_v -/
theorem word_alloc_get_clash_tree_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) REG_ALLOC_CLASH_TREE_TYPE))
      get_clash_tree word_alloc_get_clash_tree_v := by replayed

/- HOL4: (NUM --> NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) full_ssa_cc_trans word_alloc_full_ssa_cc_trans_v -/
theorem word_alloc_full_ssa_cc_trans_v_thm :
    Arrow NUM (Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE)) full_ssa_cc_trans word_alloc_full_ssa_cc_trans_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) force_rename word_alloc_force_rename_v -/
theorem word_alloc_force_rename_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) force_rename
      word_alloc_force_rename_v := by replayed

/- HOL4: (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE) --> SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE NUM))))
    fix_inconsistencies word_alloc_fix_inconsistencies_v -/
theorem word_alloc_fix_inconsistencies_v_thm :
    Arrow (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE))
      (Arrow (SPTREE_SPT_TYPE NUM)
        (Arrow (SPTREE_SPT_TYPE NUM)
          (Arrow NUM
            (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE NUM)))))))
      fix_inconsistencies word_alloc_fix_inconsistencies_v := by replayed

/- HOL4: (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE) --> LIST_TYPE NUM --> SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM -->
   NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE
     (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM))))) fake_moves
    word_alloc_fake_moves_v -/
theorem word_alloc_fake_moves_v_thm :
    Arrow (OPTION_TYPE (SUM_TYPE UNIT_TYPE UNIT_TYPE))
      (Arrow (LIST_TYPE NUM)
        (Arrow (SPTREE_SPT_TYPE NUM)
          (Arrow (SPTREE_SPT_TYPE NUM)
            (Arrow NUM
              (PAIR_TYPE WORDLANG_PROG_TYPE
                (PAIR_TYPE WORDLANG_PROG_TYPE
                  (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)))))))))
      fake_moves word_alloc_fake_moves_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE) fake_move word_alloc_fake_move_v -/
theorem word_alloc_fake_move_v_thm : Arrow NUM WORDLANG_PROG_TYPE fake_move word_alloc_fake_move_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> BOOL) every_even_colour word_alloc_every_even_colour_v -/
theorem word_alloc_every_even_colour_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) BOOL every_even_colour word_alloc_every_even_colour_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM) even_list word_alloc_even_list_v -/
theorem word_alloc_even_list_v_thm : Arrow NUM (LIST_TYPE NUM) even_list word_alloc_even_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
    canonize_moves word_alloc_canonize_moves_v -/
theorem word_alloc_canonize_moves_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      canonize_moves word_alloc_canonize_moves_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE NUM NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) canonize_moves_aux word_alloc_canonize_moves_aux_v -/
theorem word_alloc_canonize_moves_aux_v_thm :
    Arrow NUM
      (Arrow (PAIR_TYPE NUM NUM)
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
              (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))))
      canonize_moves_aux word_alloc_canonize_moves_aux_v := by replayed

/- HOL4: (LIST_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> SPTREE_SPT_TYPE UNIT_TYPE) big_union word_alloc_big_union_v -/
theorem word_alloc_big_union_v_thm :
    Arrow (LIST_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (SPTREE_SPT_TYPE UNIT_TYPE) big_union word_alloc_big_union_v := by replayed

/- HOL4: ((NUM --> NUM) --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) apply_nummaps_key word_alloc_apply_nummaps_key_v -/
theorem word_alloc_apply_nummaps_key_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
      apply_nummaps_key word_alloc_apply_nummaps_key_v := by replayed

/- HOL4: ((NUM --> NUM) --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) apply_nummap_key
    word_alloc_apply_nummap_key_v -/
theorem word_alloc_apply_nummap_key_v_thm :
    Arrow (Arrow NUM NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) apply_nummap_key
      word_alloc_apply_nummap_key_v := by replayed

/- HOL4: ((NUM --> NUM) --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) apply_colour word_alloc_apply_colour_v -/
theorem word_alloc_apply_colour_v_thm :
    Arrow (Arrow NUM NUM) (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) apply_colour word_alloc_apply_colour_v := by replayed

/- HOL4: ((NUM --> NUM) --> ASM_INST_TYPE --> ASM_INST_TYPE) apply_colour_inst word_alloc_apply_colour_inst_v -/
theorem word_alloc_apply_colour_inst_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ASM_INST_TYPE ASM_INST_TYPE) apply_colour_inst word_alloc_apply_colour_inst_v := by replayed

/- HOL4: ((NUM --> NUM) --> ASM_REG_IMM_TYPE --> ASM_REG_IMM_TYPE) apply_colour_imm word_alloc_apply_colour_imm_v -/
theorem word_alloc_apply_colour_imm_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ASM_REG_IMM_TYPE ASM_REG_IMM_TYPE) apply_colour_imm word_alloc_apply_colour_imm_v := by replayed

/- HOL4: ((NUM --> NUM) --> WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) apply_colour_exp word_alloc_apply_colour_exp_v -/
theorem word_alloc_apply_colour_exp_v_thm :
    Arrow (Arrow NUM NUM) (Arrow WORDLANG_EXP_TYPE WORDLANG_EXP_TYPE) apply_colour_exp word_alloc_apply_colour_exp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) --> SPTREE_SPT_TYPE UNIT_TYPE -->
   SPTREE_SPT_TYPE UNIT_TYPE) add_call word_alloc_add_call_v -/
theorem word_alloc_add_call_v_thm :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) add_call word_alloc_add_call_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) add1_rhs_reg
    word_alloc_add1_rhs_reg_v -/
theorem word_alloc_add1_rhs_reg_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      add1_rhs_reg word_alloc_add1_rhs_reg_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) add1_rhs_mem
    word_alloc_add1_rhs_mem_v -/
theorem word_alloc_add1_rhs_mem_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      add1_rhs_mem word_alloc_add1_rhs_mem_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) add1_lhs_reg
    word_alloc_add1_lhs_reg_v -/
theorem word_alloc_add1_lhs_reg_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      add1_lhs_reg word_alloc_add1_lhs_reg_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) add1_lhs_mem
    word_alloc_add1_lhs_mem_v -/
theorem word_alloc_add1_lhs_mem_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      add1_lhs_mem word_alloc_add1_lhs_mem_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) add1_lhs_const
    word_alloc_add1_lhs_const_v -/
theorem word_alloc_add1_lhs_const_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      add1_lhs_const word_alloc_add1_lhs_const_v := by replayed

/- HOL4:  [.] (Eq CHAR v --> NUM) UNHEX unhex_v -/
theorem unhex_v_thm (v : char) :
    PRECONDITION (unhex_side v) → Arrow (ml_translator.Eq CHAR v) NUM UNHEX unhex_v := by replayed

/- HOL4:  [.] (Eq CHAR v1 --> NUM) unhex_alt unhex_alt_v -/
theorem unhex_alt_v_thm (v1 : char) :
    PRECONDITION (unhex_alt_side v1) → Arrow (ml_translator.Eq CHAR v1) NUM unhex_alt unhex_alt_v := by replayed

/- HOL4: ((NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
    PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) mapi sptree_mapi_v -/
theorem sptree_mapi_v_thm :
    Arrow
      (Arrow NUM
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
          (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
        (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      mapi sptree_mapi_v := by replayed

/- HOL4: ((NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) --> NUM) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) --> SPTREE_SPT_TYPE NUM) mapi
    sptree_mapi_1_v -/
theorem sptree_mapi_1_v_thm :
    Arrow (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) NUM))
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) (SPTREE_SPT_TYPE NUM))
      mapi sptree_mapi_1_v := by replayed

/- HOL4: ((NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
    PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) --> NUM -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))) mapi0 sptree_mapi0_v -/
theorem sptree_mapi0_v_thm :
    Arrow
      (Arrow NUM
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
          (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))
      (Arrow NUM
        (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
          (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))))
      mapi0 sptree_mapi0_v := by replayed

/- HOL4: ((NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) --> NUM) --> NUM -->
   SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) --> SPTREE_SPT_TYPE NUM) mapi0
    sptree_mapi0_1_v -/
theorem sptree_mapi0_1_v_thm :
    Arrow (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) NUM))
      (Arrow NUM
        (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))
          (SPTREE_SPT_TYPE NUM)))
      mapi0 sptree_mapi0_1_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) list_insert sptree_list_insert_v -/
theorem sptree_list_insert_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) list_insert sptree_list_insert_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE INT) inter sptree_inter_v -/
theorem sptree_inter_v_thm :
    Arrow (SPTREE_SPT_TYPE INT) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE INT)) inter sptree_inter_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) inter sptree_inter_2_v -/
theorem sptree_inter_2_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) inter
      sptree_inter_2_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE NUM) inter sptree_inter_1_v -/
theorem sptree_inter_1_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE NUM)) inter sptree_inter_1_v := by replayed

/- HOL4: ((INT --> BOOL) --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT) filter_v sptree_filter_v_v -/
theorem sptree_filter_v_v_thm :
    Arrow (Arrow INT BOOL) (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT)) filter_v sptree_filter_v_v := by replayed

/- HOL4:  [.] (Eq NUM v1 --> Eq (CHAR --> NUM) v2 --> Eq (LIST_TYPE CHAR) v3 --> NUM) s2n s2n_v -/
theorem s2n_v_thm (v1 : Nat) (v2 : char → Nat) (v3 : List char) :
    PRECONDITION (s2n_side v1 v2 v3) →
      Arrow (ml_translator.Eq NUM v1)
        (Arrow (ml_translator.Eq (Arrow CHAR NUM) v2) (Arrow (ml_translator.Eq (LIST_TYPE CHAR) v3) NUM)) s2n s2n_v := by replayed

/- HOL4: SPTREE_SPT_TYPE NUM riscv_names riscv_config_riscv_names_v -/
theorem riscv_config_riscv_names_v_thm : SPTREE_SPT_TYPE NUM riscv_names riscv_config_riscv_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE riscv_backend_config riscv_config_riscv_backend_config_v -/
theorem riscv_config_riscv_backend_config_v_thm :
    BACKEND_CONFIG_TYPE riscv_backend_config riscv_config_riscv_backend_config_v := by replayed

/- HOL4: (NUM --> STRING_TYPE --> LIST_TYPE STRING_TYPE) REPLICATE rich_list_replicate_2_v -/
theorem rich_list_replicate_2_v_thm :
    Arrow NUM (Arrow STRING_TYPE (LIST_TYPE STRING_TYPE)) REPLICATE rich_list_replicate_2_v := by replayed

/- HOL4: (NUM --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) REPLICATE
    rich_list_replicate_1_v -/
theorem rich_list_replicate_1_v_thm :
    Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))) REPLICATE
      rich_list_replicate_1_v := by replayed

/- HOL4: (LIST_TYPE NUM --> NUM) MAX_LIST rich_list_max_list_v -/
theorem rich_list_max_list_v_thm : Arrow (LIST_TYPE NUM) NUM MAX_LIST rich_list_max_list_v := by replayed

/- HOL4: (NUM --> BOOL) is_alloc_var reg_alloc_is_alloc_var_v -/
theorem reg_alloc_is_alloc_var_v_thm : Arrow NUM BOOL is_alloc_var reg_alloc_is_alloc_var_v := by replayed

/- HOL4: ((NUM --> NUM) --> LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE -->
   OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) check_partial_col
    reg_alloc_check_partial_col_v -/
theorem reg_alloc_check_partial_col_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow (LIST_TYPE NUM)
        (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
          (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
            (OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))))
      check_partial_col reg_alloc_check_partial_col_v := by replayed

/- HOL4: ((NUM --> NUM) --> SPTREE_SPT_TYPE UNIT_TYPE -->
   OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) check_col reg_alloc_check_col_v -/
theorem reg_alloc_check_col_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
        (OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
      check_col reg_alloc_check_col_v := by replayed

/- HOL4: ((NUM --> NUM) --> REG_ALLOC_CLASH_TREE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE -->
   OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) check_clash_tree
    reg_alloc_check_clash_tree_v -/
theorem reg_alloc_check_clash_tree_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow REG_ALLOC_CLASH_TREE_TYPE
        (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
          (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
            (OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))))
      check_clash_tree reg_alloc_check_clash_tree_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE BOOL INT) --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) ws_to_display preslang_ws_to_display_v -/
theorem preslang_ws_to_display_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE BOOL INT)) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) ws_to_display preslang_ws_to_display_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   APP_LIST_TYPE STRING_TYPE) word_to_strs preslang_word_to_strs_v -/
theorem preslang_word_to_strs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
      (APP_LIST_TYPE STRING_TYPE) word_to_strs preslang_word_to_strs_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> APP_LIST_TYPE WORDLANG_PROG_TYPE) word_seqs preslang_word_seqs_v -/
theorem preslang_word_seqs_v_thm :
    Arrow WORDLANG_PROG_TYPE (APP_LIST_TYPE WORDLANG_PROG_TYPE) word_seqs preslang_word_seqs_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> WORDLANG_PROG_TYPE --> DISPLAYLANG_SEXP_TYPE) word_prog_to_display
    preslang_word_prog_to_display_v -/
theorem preslang_word_prog_to_display_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow WORDLANG_PROG_TYPE DISPLAYLANG_SEXP_TYPE)) word_prog_to_display
      preslang_word_prog_to_display_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE -->
   OPTION_TYPE
     (PAIR_TYPE (LIST_TYPE NUM)
        (PAIR_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
           (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM)))) --> DISPLAYLANG_SEXP_TYPE) word_prog_to_display_ret
    preslang_word_prog_to_display_ret_v -/
theorem preslang_word_prog_to_display_ret_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE STRING_TYPE)
        (Arrow
          (OPTION_TYPE
            (PAIR_TYPE (LIST_TYPE NUM)
              (PAIR_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
                (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM)))))
          DISPLAYLANG_SEXP_TYPE))
      word_prog_to_display_ret preslang_word_prog_to_display_ret_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> LIST_TYPE WORDLANG_PROG_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    word_prog_to_display_list preslang_word_prog_to_display_list_v -/
theorem preslang_word_prog_to_display_list_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow (LIST_TYPE WORDLANG_PROG_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))
      word_prog_to_display_list preslang_word_prog_to_display_list_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE -->
   OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM))) --> DISPLAYLANG_SEXP_TYPE)
    word_prog_to_display_handler preslang_word_prog_to_display_handler_v -/
theorem preslang_word_prog_to_display_handler_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE STRING_TYPE)
        (Arrow (OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM)))) DISPLAYLANG_SEXP_TYPE))
      word_prog_to_display_handler preslang_word_prog_to_display_handler_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a)) -->
   DISPLAYLANG_SEXP_TYPE) word_fun_to_display preslang_word_fun_to_display_v -/
theorem preslang_word_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a))) DISPLAYLANG_SEXP_TYPE) word_fun_to_display
      preslang_word_fun_to_display_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) word_exp_to_display preslang_word_exp_to_display_v -/
theorem preslang_word_exp_to_display_v_thm :
    Arrow WORDLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE word_exp_to_display preslang_word_exp_to_display_v := by replayed

/- HOL4: (LIST_TYPE WORDLANG_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) word_exp_to_display_list
    preslang_word_exp_to_display_list_v -/
theorem preslang_word_exp_to_display_list_v_thm :
    Arrow (LIST_TYPE WORDLANG_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) word_exp_to_display_list
      preslang_word_exp_to_display_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) --> APP_LIST_TYPE STRING_TYPE)
    stack_to_strs preslang_stack_to_strs_v -/
theorem preslang_stack_to_strs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
      (APP_LIST_TYPE STRING_TYPE) stack_to_strs preslang_stack_to_strs_v := by replayed

/- HOL4: (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> DISPLAYLANG_SEXP_TYPE) num_sets_to_display
    preslang_num_sets_to_display_v -/
theorem preslang_num_sets_to_display_v_thm :
    Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) DISPLAYLANG_SEXP_TYPE num_sets_to_display
      preslang_num_sets_to_display_v := by replayed

/- HOL4: (LIST_TYPE LABLANG_SEC_TYPE --> APP_LIST_TYPE STRING_TYPE) lab_to_strs preslang_lab_to_strs_v -/
theorem preslang_lab_to_strs_v_thm :
    Arrow (LIST_TYPE LABLANG_SEC_TYPE) (APP_LIST_TYPE STRING_TYPE) lab_to_strs preslang_lab_to_strs_v := by replayed

/- HOL4: PRESLANG_TAP_CONFIG_TYPE default_tap_config preslang_default_tap_config_v -/
theorem preslang_default_tap_config_v_thm :
    PRESLANG_TAP_CONFIG_TYPE default_tap_config preslang_default_tap_config_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
        (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))) -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
        (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM))))) pmov parmove_pmov_v -/
theorem parmove_pmov_v_thm :
    Arrow
      (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
        (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
          (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))))
      (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
        (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))
          (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM)))))
      pmov parmove_pmov_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM))) parmove
    parmove_parmove_v -/
theorem parmove_parmove_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) (OPTION_TYPE NUM))) parmove
      parmove_parmove_v := by replayed

/- HOL4: EqualityType a ⇒
  (Eq
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
        (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
           (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a))))) v24 -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
        (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a))))) fstep parmove_fstep_v -/
theorem parmove_fstep_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v24 : List (Option α × Option α) × List (Option α × Option α) × List (Option α × Option α)) :
    EqualityType a →
      Arrow
        (ml_translator.Eq
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
              (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))))
          v24)
        (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))
            (LIST_TYPE (PAIR_TYPE (OPTION_TYPE a) (OPTION_TYPE a)))))
        fstep parmove_fstep_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> NUM) num_from_hex_string_alt num_from_hex_string_alt_v -/
theorem num_from_hex_string_alt_v_thm :
    Arrow (LIST_TYPE CHAR) NUM num_from_hex_string_alt num_from_hex_string_alt_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> NUM) num_from_dec_string_alt num_from_dec_string_alt_v -/
theorem num_from_dec_string_alt_v_thm :
    Arrow (LIST_TYPE CHAR) NUM num_from_dec_string_alt num_from_dec_string_alt_v := by replayed

/- HOL4: (APP_LIST_TYPE a --> APP_LIST_TYPE a --> APP_LIST_TYPE a) SmartAppend misc_smartappend_v -/
theorem misc_smartappend_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (APP_LIST_TYPE a) (Arrow (APP_LIST_TYPE a) (APP_LIST_TYPE a)) SmartAppend misc_smartappend_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM) max3 misc_max3_v -/
theorem misc_max3_v_thm : Arrow NUM (Arrow NUM (Arrow NUM NUM)) max3 misc_max3_v := by replayed

/- HOL4: SPTREE_SPT_TYPE NUM mips_names mips_config_mips_names_v -/
theorem mips_config_mips_names_v_thm : SPTREE_SPT_TYPE NUM mips_names mips_config_mips_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE mips_backend_config mips_config_mips_backend_config_v -/
theorem mips_config_mips_backend_config_v_thm :
    BACKEND_CONFIG_TYPE mips_backend_config mips_config_mips_backend_config_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) -->
   OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) oEL list_oel_2_v -/
theorem list_oel_2_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
        (OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
      oEL list_oel_2_v := by replayed

/- HOL4: (NUM -->
   LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
    oEL list_oel_1_v -/
theorem list_oel_1_v_thm :
    Arrow NUM
      (Arrow
        (LIST_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))))
        (OPTION_TYPE
          (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))))
      oEL list_oel_1_v := by replayed

/- HOL4: ((NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) --> LIST_TYPE NUM --> LIST_TYPE WORDLANG_PROG_TYPE -->
   LIST_TYPE WORDLANG_PROG_TYPE) MAP2 list_map2_v -/
theorem list_map2_v_thm :
    Arrow (Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE))
      (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE WORDLANG_PROG_TYPE) (LIST_TYPE WORDLANG_PROG_TYPE))) MAP2 list_map2_v := by replayed

/- HOL4: ((OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> PAIR_TYPE NUM WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) -->
   LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) --> LIST_TYPE (PAIR_TYPE NUM WORDLANG_PROG_TYPE) -->
   LIST_TYPE WORDLANG_PROG_TYPE) MAP2 list_map2_1_v -/
theorem list_map2_1_v_thm :
    Arrow (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) (Arrow (PAIR_TYPE NUM WORDLANG_PROG_TYPE) WORDLANG_PROG_TYPE))
      (Arrow (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
        (Arrow (LIST_TYPE (PAIR_TYPE NUM WORDLANG_PROG_TYPE)) (LIST_TYPE WORDLANG_PROG_TYPE)))
      MAP2 list_map2_1_v := by replayed

/- HOL4: (LABLANG_SEC_TYPE --> NUM) Section_num lablang_section_num_v -/
theorem lablang_section_num_v_thm : Arrow LABLANG_SEC_TYPE NUM Section_num lablang_section_num_v := by replayed

/- HOL4: (LABLANG_SEC_TYPE --> BACKEND_COMMON_METADATA_TYPE) Section_metadata lablang_section_metadata_v -/
theorem lablang_section_metadata_v_thm :
    Arrow LABLANG_SEC_TYPE BACKEND_COMMON_METADATA_TYPE Section_metadata lablang_section_metadata_v := by replayed

/- HOL4: (CHAR --> BOOL) isHexDigit ishexdigit_v -/
theorem ishexdigit_v_thm : Arrow CHAR BOOL isHexDigit ishexdigit_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
   APP_LIST_TYPE STRING_TYPE) x64_export export_x64_x64_export_v -/
theorem export_x64_x64_export_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)))))))
      x64_export export_x64_x64_export_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) windows_ffi_asm export_x64_windows_ffi_asm_v -/
theorem export_x64_windows_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) windows_ffi_asm export_x64_windows_ffi_asm_v := by replayed

/- HOL4: (BOOL --> BOOL --> APP_LIST_TYPE STRING_TYPE) startup export_x64_startup_v -/
theorem export_x64_startup_v_thm :
    Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)) export_x64.startup export_x64_startup_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) ffi_asm export_x64_ffi_asm_v -/
theorem export_x64_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) export_x64.ffi_asm export_x64_ffi_asm_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) --> LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) export_funcs export_x64_export_funcs_v -/
theorem export_x64_export_funcs_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))
      (Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) export_x64.export_funcs export_x64_export_funcs_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   APP_LIST_TYPE STRING_TYPE) export_func export_x64_export_func_v -/
theorem export_x64_export_func_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) (APP_LIST_TYPE STRING_TYPE))
      export_x64.export_func export_x64_export_func_v := by replayed

/- HOL4: (STRING_TYPE --> (a --> STRING_TYPE) --> LIST_TYPE a --> APP_LIST_TYPE STRING_TYPE) words_line export_words_line_v -/
theorem export_words_line_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow STRING_TYPE (Arrow (Arrow a STRING_TYPE) (Arrow (LIST_TYPE a) (APP_LIST_TYPE STRING_TYPE))) «export».words_line
      export_words_line_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) word_to_string export_word_to_string_v -/
theorem export_word_to_string_v_thm : Arrow NUM STRING_TYPE «export».word_to_string export_word_to_string_v := by replayed

/- HOL4: ((LIST_TYPE b --> APP_LIST_TYPE a) --> LIST_TYPE b --> APP_LIST_TYPE a) split16 export_split16_v -/
theorem export_split16_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE b) (APP_LIST_TYPE a)) (Arrow (LIST_TYPE b) (APP_LIST_TYPE a)) «export».split16
      export_split16_v := by replayed

/- HOL4: (BOOL --> BOOL --> APP_LIST_TYPE STRING_TYPE) startup export_riscv_startup_v -/
theorem export_riscv_startup_v_thm :
    Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)) export_riscv.startup export_riscv_startup_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
   APP_LIST_TYPE STRING_TYPE) riscv_export export_riscv_riscv_export_v -/
theorem export_riscv_riscv_export_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)))))))
      riscv_export export_riscv_riscv_export_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) ffi_asm export_riscv_ffi_asm_v -/
theorem export_riscv_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) export_riscv.ffi_asm export_riscv_ffi_asm_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) --> LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) export_funcs export_riscv_export_funcs_v -/
theorem export_riscv_export_funcs_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))
      (Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) export_riscv.export_funcs export_riscv_export_funcs_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   APP_LIST_TYPE STRING_TYPE) export_func export_riscv_export_func_v -/
theorem export_riscv_export_func_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) (APP_LIST_TYPE STRING_TYPE))
      export_riscv.export_func export_riscv_export_func_v := by replayed

/- HOL4: LIST_TYPE STRING_TYPE preamble export_preamble_v -/
theorem export_preamble_v_thm : LIST_TYPE STRING_TYPE «export».preamble export_preamble_v := by replayed

/- HOL4: STRING_TYPE newl_strlit export_newl_strlit_v -/
theorem export_newl_strlit_v_thm : STRING_TYPE «export».newl_strlit export_newl_strlit_v := by replayed

/- HOL4: (BOOL --> BOOL --> APP_LIST_TYPE STRING_TYPE) startup export_mips_startup_v -/
theorem export_mips_startup_v_thm :
    Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)) export_mips.startup export_mips_startup_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE NUM -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE STRING_TYPE --> BOOL --> BOOL -->
   APP_LIST_TYPE STRING_TYPE) mips_export export_mips_mips_export_v -/
theorem export_mips_mips_export_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE WORD)
        (Arrow (LIST_TYPE NUM)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE STRING_TYPE) (Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)))))))
      mips_export export_mips_mips_export_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) ffi_asm export_mips_ffi_asm_v -/
theorem export_mips_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) export_mips.ffi_asm export_mips_ffi_asm_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) --> LIST_TYPE STRING_TYPE -->
   APP_LIST_TYPE STRING_TYPE) export_funcs export_mips_export_funcs_v -/
theorem export_mips_export_funcs_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))
      (Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE)) export_mips.export_funcs export_mips_export_funcs_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   APP_LIST_TYPE STRING_TYPE) export_func export_mips_export_func_v -/
theorem export_mips_export_func_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))) (APP_LIST_TYPE STRING_TYPE))
      export_mips.export_func export_mips_export_func_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)))) get_sym_labels export_get_sym_labels_v -/
theorem export_get_sym_labels_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)))
      (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)))) «export».get_sym_labels
      export_get_sym_labels_v := by replayed

/- HOL4: (PAIR_TYPE INT (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)))) -->
   PAIR_TYPE STRING_TYPE (PAIR_TYPE a b) -->
   PAIR_TYPE INT (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))) get_sym_label
    export_get_sym_label_v -/
theorem export_get_sym_label_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE INT (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b)))))
      (Arrow (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))
        (PAIR_TYPE INT (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE a b))))))
      «export».get_sym_label export_get_sym_label_v := by replayed

/- HOL4: (CHAR --> STRING_TYPE) escape_sym_char export_escape_sym_char_v -/
theorem export_escape_sym_char_v_thm :
    Arrow CHAR STRING_TYPE «export».escape_sym_char export_escape_sym_char_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) --> APP_LIST_TYPE STRING_TYPE) emit_symbols
    export_emit_symbols_v -/
theorem export_emit_symbols_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))) (APP_LIST_TYPE STRING_TYPE)
      «export».emit_symbols export_emit_symbols_v := by replayed

/- HOL4: (APP_LIST_TYPE STRING_TYPE --> PAIR_TYPE a (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> APP_LIST_TYPE STRING_TYPE)
    emit_symbol export_emit_symbol_v -/
theorem export_emit_symbol_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (APP_LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE a (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) (APP_LIST_TYPE STRING_TYPE)) «export».emit_symbol
      export_emit_symbol_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> BOOL --> LIST_TYPE STRING_TYPE) data_section export_data_section_v -/
theorem export_data_section_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow BOOL (LIST_TYPE STRING_TYPE)) «export».data_section export_data_section_v := by replayed

/- HOL4: LIST_TYPE STRING_TYPE data_buffer export_data_buffer_v -/
theorem export_data_buffer_v_thm : LIST_TYPE STRING_TYPE «export».data_buffer export_data_buffer_v := by replayed

/- HOL4: ((a --> STRING_TYPE) --> LIST_TYPE a --> LIST_TYPE STRING_TYPE) comma_cat export_comma_cat_v -/
theorem export_comma_cat_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a STRING_TYPE) (Arrow (LIST_TYPE a) (LIST_TYPE STRING_TYPE)) «export».comma_cat export_comma_cat_v := by replayed

/- HOL4: STRING_TYPE comm_strlit export_comm_strlit_v -/
theorem export_comm_strlit_v_thm : STRING_TYPE «export».comm_strlit export_comm_strlit_v := by replayed

/- HOL4: LIST_TYPE STRING_TYPE code_buffer export_code_buffer_v -/
theorem export_code_buffer_v_thm : LIST_TYPE STRING_TYPE «export».code_buffer export_code_buffer_v := by replayed

/- HOL4: (WORD8 --> STRING_TYPE) byte_to_string export_byte_to_string_v -/
theorem export_byte_to_string_v_thm : Arrow WORD STRING_TYPE «export».byte_to_string export_byte_to_string_v := by replayed

/- HOL4: (BOOL --> BOOL --> APP_LIST_TYPE STRING_TYPE) startup export_arm8_startup_v -/
theorem export_arm8_startup_v_thm :
    Arrow BOOL (Arrow BOOL (APP_LIST_TYPE STRING_TYPE)) export_arm8.startup export_arm8_startup_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> APP_LIST_TYPE STRING_TYPE) ffi_asm export_arm8_ffi_asm_v -/
theorem export_arm8_ffi_asm_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (APP_LIST_TYPE STRING_TYPE) export_arm8.ffi_asm export_arm8_ffi_asm_v := by replayed

end from_wordProg
