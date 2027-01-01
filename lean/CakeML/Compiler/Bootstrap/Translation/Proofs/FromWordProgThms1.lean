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

/- HOL4: SPTREE_SPT_TYPE NUM x64_names x64_config_x64_names_v -/
theorem x64_config_x64_names_v_thm : SPTREE_SPT_TYPE NUM x64_names x64_config_x64_names_v := by replayed

/- HOL4: BACKEND_CONFIG_TYPE x64_backend_config x64_config_x64_backend_config_v -/
theorem x64_config_x64_backend_config_v_thm :
    BACKEND_CONFIG_TYPE x64_backend_config x64_config_x64_backend_config_v := by replayed

/- HOL4: NUM store_consts_stub_location wordlang_store_consts_stub_location_v -/
theorem wordlang_store_consts_stub_location_v_thm :
    NUM store_consts_stub_location wordlang_store_consts_stub_location_v := by replayed

/- HOL4: NUM raise_stub_location wordlang_raise_stub_location_v -/
theorem wordlang_raise_stub_location_v_thm : NUM raise_stub_location wordlang_raise_stub_location_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> NUM) max_var wordlang_max_var_v -/
theorem wordlang_max_var_v_thm : Arrow NUM (Arrow WORDLANG_PROG_TYPE NUM) max_var wordlang_max_var_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> NUM) max_var_inst wordlang_max_var_inst_v -/
theorem wordlang_max_var_inst_v_thm :
    Arrow NUM (Arrow ASM_INST_TYPE NUM) max_var_inst wordlang_max_var_inst_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> NUM) max_var_exp wordlang_max_var_exp_v -/
theorem wordlang_max_var_exp_v_thm : Arrow WORDLANG_EXP_TYPE NUM max_var_exp wordlang_max_var_exp_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> OPTION_TYPE ASM_ADDR_TYPE) exp_to_addr wordlang_exp_to_addr_v -/
theorem wordlang_exp_to_addr_v_thm :
    Arrow WORDLANG_EXP_TYPE (OPTION_TYPE ASM_ADDR_TYPE) exp_to_addr wordlang_exp_to_addr_v := by replayed

/- HOL4: (NUM --> (NUM --> BOOL) --> ASM_INST_TYPE --> BOOL) every_var_inst wordlang_every_var_inst_v -/
theorem wordlang_every_var_inst_v_thm :
    Arrow NUM (Arrow (Arrow NUM BOOL) (Arrow ASM_INST_TYPE BOOL)) every_var_inst wordlang_every_var_inst_v := by replayed

/- HOL4: ((NUM --> BOOL) --> ASM_REG_IMM_TYPE --> BOOL) every_var_imm wordlang_every_var_imm_v -/
theorem wordlang_every_var_imm_v_thm :
    Arrow (Arrow NUM BOOL) (Arrow ASM_REG_IMM_TYPE BOOL) every_var_imm wordlang_every_var_imm_v := by replayed

/- HOL4: ((NUM --> BOOL) --> WORDLANG_PROG_TYPE --> BOOL) every_stack_var wordlang_every_stack_var_v -/
theorem wordlang_every_stack_var_v_thm :
    Arrow (Arrow NUM BOOL) (Arrow WORDLANG_PROG_TYPE BOOL) every_stack_var wordlang_every_stack_var_v := by replayed

/- HOL4: ((NUM --> BOOL) --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> BOOL) every_name
    wordlang_every_name_v -/
theorem wordlang_every_name_v_thm :
    Arrow (Arrow NUM BOOL) (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) BOOL) every_name
      wordlang_every_name_v := by replayed

/- HOL4: (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM) cutsets_max wordlang_cutsets_max_v -/
theorem wordlang_cutsets_max_v_thm :
    Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) NUM cutsets_max wordlang_cutsets_max_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) SimpSeq word_unreach_simpseq_v -/
theorem word_unreach_simpseq_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) SimpSeq word_unreach_simpseq_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) Seq_assoc_right word_unreach_seq_assoc_right_v -/
theorem word_unreach_seq_assoc_right_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) Seq_assoc_right word_unreach_seq_assoc_right_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) remove_unreach word_unreach_remove_unreach_v -/
theorem word_unreach_remove_unreach_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE remove_unreach word_unreach_remove_unreach_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> LIST_TYPE (PAIR_TYPE NUM NUM) --> LIST_TYPE (PAIR_TYPE NUM NUM)) merge_moves
    word_unreach_merge_moves_v -/
theorem word_unreach_merge_moves_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (LIST_TYPE (PAIR_TYPE NUM NUM)))
      word_unreach.merge_moves word_unreach_merge_moves_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) WORDLANG_PROG_TYPE)))
    dest_Seq_Move word_unreach_dest_seq_move_v -/
theorem word_unreach_dest_seq_move_v_thm :
    Arrow WORDLANG_PROG_TYPE (OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) WORDLANG_PROG_TYPE)))
      dest_Seq_Move word_unreach_dest_seq_move_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) -->
   PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))))
    next_n_oracle word_to_word_next_n_oracle_v -/
theorem word_to_word_next_n_oracle_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
        (PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM))) (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))))
      next_n_oracle word_to_word_next_n_oracle_v := by replayed

/- HOL4: (WORD_TO_WORD_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a))) -->
   PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a))))) compile word_to_word_compile_v -/
theorem word_to_word_compile_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow WORD_TO_WORD_CONFIG_TYPE
      (Arrow ASM_ASM_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a))))
          (PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE a)))))))
      word_to_word.compile word_to_word_compile_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) wStackLoad word_to_stack_wstackload_v -/
theorem word_to_stack_wstackload_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE) wStackLoad
      word_to_stack_wstackload_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> NUM --> ASM_ADDR_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) wShareInst
    word_to_stack_wshareinst_v -/
theorem word_to_stack_wshareinst_v_thm :
    Arrow ASM_MEMOP_TYPE (Arrow NUM (Arrow ASM_ADDR_TYPE (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE)))
      wShareInst word_to_stack_wshareinst_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> NUM --> NUM --> LIST_TYPE NUM) write_bitmap word_to_stack_write_bitmap_v -/
theorem word_to_stack_write_bitmap_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (Arrow NUM (Arrow NUM (LIST_TYPE NUM)))) write_bitmap
      word_to_stack_write_bitmap_v := by replayed

/- HOL4: ((NUM --> STACKLANG_PROG_TYPE) --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) wRegWrite2
    word_to_stack_wregwrite2_v -/
theorem word_to_stack_wregwrite2_v_thm :
    Arrow (Arrow NUM STACKLANG_PROG_TYPE) (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE))
      wRegWrite2 word_to_stack_wregwrite2_v := by replayed

/- HOL4: ((NUM --> STACKLANG_PROG_TYPE) --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) wRegWrite1
    word_to_stack_wregwrite1_v -/
theorem word_to_stack_wregwrite1_v_thm :
    Arrow (Arrow NUM STACKLANG_PROG_TYPE) (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE))
      wRegWrite1 word_to_stack_wregwrite1_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) NUM) wReg2
    word_to_stack_wreg2_v -/
theorem word_to_stack_wreg2_v_thm :
    Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) NUM)) wReg2
      word_to_stack_wreg2_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) NUM) wReg1
    word_to_stack_wreg1_v -/
theorem word_to_stack_wreg1_v_thm :
    Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) NUM)) wReg1
      word_to_stack_wreg1_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM --> LIST_TYPE NUM) word_list word_to_stack_word_list_v -/
theorem word_to_stack_word_list_v_thm :
    Arrow (LIST_TYPE BOOL) (Arrow NUM (LIST_TYPE NUM)) (fun xs d => word_list (List.map (fun x => decide x) xs) d)
      word_to_stack_word_list_v := by replayed

/- HOL4: (PAIR_TYPE (SUM_TYPE NUM NUM) (SUM_TYPE NUM NUM) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE)
    wMoveSingle word_to_stack_wmovesingle_v -/
theorem word_to_stack_wmovesingle_v_thm :
    Arrow (PAIR_TYPE (SUM_TYPE NUM NUM) (SUM_TYPE NUM NUM))
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE) wMoveSingle word_to_stack_wmovesingle_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE (SUM_TYPE NUM NUM) (SUM_TYPE NUM NUM)) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) -->
   STACKLANG_PROG_TYPE) wMoveAux word_to_stack_wmoveaux_v -/
theorem word_to_stack_wmoveaux_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE (SUM_TYPE NUM NUM) (SUM_TYPE NUM NUM)))
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE) wMoveAux word_to_stack_wmoveaux_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) wMove
    word_to_stack_wmove_v -/
theorem word_to_stack_wmove_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE) wMove
      word_to_stack_wmove_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> PAIR_TYPE (APP_LIST_TYPE NUM) NUM -->
   PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)) wLive
    word_to_stack_wlive_v -/
theorem word_to_stack_wlive_v_thm :
    Arrow NUM
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
        (Arrow (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)
          (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
            (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)))))
      wLive word_to_stack_wlive_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> ASM_INST_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) wInst
    word_to_stack_winst_v -/
theorem word_to_stack_winst_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow ASM_INST_TYPE (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE)) wInst
      word_to_stack_winst_v := by replayed

/- HOL4: (NUM --> STACKLANG_PROG_TYPE) store_consts_stub word_to_stack_store_consts_stub_v -/
theorem word_to_stack_store_consts_stub_v_thm :
    Arrow NUM STACKLANG_PROG_TYPE store_consts_stub word_to_stack_store_consts_stub_v := by replayed

/- HOL4: (BOOL --> SUM_TYPE NUM NUM --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) StackHandlerArgs
    word_to_stack_stackhandlerargs_v -/
theorem word_to_stack_stackhandlerargs_v_thm :
    Arrow BOOL (Arrow (SUM_TYPE NUM NUM) (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE)))
      (fun perf dest arg_count kf => StackHandlerArgs (decide perf) dest arg_count kf) word_to_stack_stackhandlerargs_v := by replayed

/- HOL4: (SUM_TYPE NUM NUM --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) StackArgs
    word_to_stack_stackargs_v -/
theorem word_to_stack_stackargs_v_thm :
    Arrow (SUM_TYPE NUM NUM) (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE)) StackArgs
      word_to_stack_stackargs_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) stack_move word_to_stack_stack_move_v -/
theorem word_to_stack_stack_move_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE)))) stack_move
      word_to_stack_stack_move_v := by replayed

/- HOL4: (SUM_TYPE NUM NUM --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> NUM) stack_free word_to_stack_stack_free_v -/
theorem word_to_stack_stack_free_v_thm :
    Arrow (SUM_TYPE NUM NUM) (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) NUM)) stack_free
      word_to_stack_stack_free_v := by replayed

/- HOL4: (SUM_TYPE NUM NUM --> NUM --> NUM --> NUM) stack_arg_count word_to_stack_stack_arg_count_v -/
theorem word_to_stack_stack_arg_count_v_thm :
    Arrow (SUM_TYPE NUM NUM) (Arrow NUM (Arrow NUM NUM)) stack_arg_count word_to_stack_stack_arg_count_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> LIST_TYPE NUM --> NUM) skip_free word_to_stack_skip_free_v -/
theorem word_to_stack_skip_free_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (Arrow (LIST_TYPE NUM) NUM) skip_free word_to_stack_skip_free_v := by replayed

/- HOL4: (NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) SeqStackFree word_to_stack_seqstackfree_v -/
theorem word_to_stack_seqstackfree_v_thm :
    Arrow NUM (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE) SeqStackFree word_to_stack_seqstackfree_v := by replayed

/- HOL4: (BOOL --> NUM --> STACKLANG_PROG_TYPE) raise_stub word_to_stack_raise_stub_v -/
theorem word_to_stack_raise_stub_v_thm :
    Arrow BOOL (Arrow NUM STACKLANG_PROG_TYPE) (fun perf k => raise_stub (decide perf) k) word_to_stack_raise_stub_v := by replayed

/- HOL4: (BOOL --> NUM --> NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE) PushHandler
    word_to_stack_pushhandler_v -/
theorem word_to_stack_pushhandler_v_thm :
    Arrow BOOL (Arrow NUM (Arrow NUM (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) STACKLANG_PROG_TYPE)))
      (fun perf l1 l2 kf => PushHandler (decide perf) l1 l2 kf) word_to_stack_pushhandler_v := by replayed

/- HOL4: (BOOL --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE) PopHandler
    word_to_stack_pophandler_v -/
theorem word_to_stack_pophandler_v_thm :
    Arrow BOOL (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE))
      (fun perf kf p => PopHandler (decide perf) kf p) word_to_stack_pophandler_v := by replayed

/- HOL4: NUM perf_rsp word_to_stack_perf_rsp_v -/
theorem word_to_stack_perf_rsp_v_thm : NUM perf_rsp word_to_stack_perf_rsp_v := by replayed

/- HOL4: NUM perf_rbp word_to_stack_perf_rbp_v -/
theorem word_to_stack_perf_rbp_v_thm : NUM perf_rbp word_to_stack_perf_rbp_v := by replayed

/- HOL4: STACKLANG_PROG_TYPE perf_call_suffix word_to_stack_perf_call_suffix_v -/
theorem word_to_stack_perf_call_suffix_v_thm :
    STACKLANG_PROG_TYPE perf_call_suffix word_to_stack_perf_call_suffix_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> STACKLANG_PROG_TYPE) perf_call_prefix word_to_stack_perf_call_prefix_v -/
theorem word_to_stack_perf_call_prefix_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) perf_call_prefix word_to_stack_perf_call_prefix_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> NUM) num_stack_ret word_to_stack_num_stack_ret_v -/
theorem word_to_stack_num_stack_ret_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) NUM) num_stack_ret word_to_stack_num_stack_ret_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE (APP_LIST_TYPE NUM) NUM --> PAIR_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM) NUM)
    insert_bitmap word_to_stack_insert_bitmap_v -/
theorem word_to_stack_insert_bitmap_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (PAIR_TYPE (APP_LIST_TYPE NUM) NUM) (PAIR_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM) NUM))
      insert_bitmap word_to_stack_insert_bitmap_v := by replayed

/- HOL4: (BOOL --> NUM) handler_slots word_to_stack_handler_slots_v -/
theorem word_to_stack_handler_slots_v_thm :
    Arrow BOOL NUM (fun perf => handler_slots (decide perf)) word_to_stack_handler_slots_v := by replayed

/- HOL4: (NUM --> OPTION_TYPE NUM --> SUM_TYPE NUM NUM) format_var word_to_stack_format_var_v -/
theorem word_to_stack_format_var_v_thm :
    Arrow NUM (Arrow (OPTION_TYPE NUM) (SUM_TYPE NUM NUM)) format_var word_to_stack_format_var_v := by replayed

/- HOL4: (BOOL --> BOOL --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> LIST_TYPE NUM --> STACKLANG_PROG_TYPE --> STACKLANG_PROG_TYPE)
    copy_ret word_to_stack_copy_ret_v -/
theorem word_to_stack_copy_ret_v_thm :
    Arrow BOOL
      (Arrow BOOL
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
          (Arrow (LIST_TYPE NUM) (Arrow STACKLANG_PROG_TYPE STACKLANG_PROG_TYPE))))
      (fun perf is_handle kf vs kont => copy_ret (decide perf) (decide is_handle) kf vs kont) word_to_stack_copy_ret_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> STACKLANG_PROG_TYPE) copy_ret_aux word_to_stack_copy_ret_aux_v -/
theorem word_to_stack_copy_ret_aux_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM STACKLANG_PROG_TYPE)) copy_ret_aux word_to_stack_copy_ret_aux_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE BOOL INT) --> NUM --> LIST_TYPE NUM) const_words_to_bitmap
    word_to_stack_const_words_to_bitmap_v -/
theorem word_to_stack_const_words_to_bitmap_v_thm :
    Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE BOOL INT)) (Arrow NUM (LIST_TYPE NUM))) const_words_to_bitmap
      word_to_stack_const_words_to_bitmap_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (APP_LIST_TYPE NUM) NUM -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
     (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (APP_LIST_TYPE NUM) NUM))) compile_word_to_stack
    word_to_stack_compile_word_to_stack_v -/
theorem word_to_stack_compile_word_to_stack_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BOOL
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
            (Arrow (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)
              (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
                (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)))))))
      (fun asm_conf perf k a a_1 => compile_word_to_stack asm_conf (decide perf) k a a_1)
      word_to_stack_compile_word_to_stack_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (LIST_TYPE NUM)
     (PAIR_TYPE WORD_TO_STACK_CONFIG_TYPE
        (PAIR_TYPE (LIST_TYPE NUM)
           (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))))) compile
    word_to_stack_compile_v -/
theorem word_to_stack_compile_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BOOL
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE (LIST_TYPE NUM)
            (PAIR_TYPE WORD_TO_STACK_CONFIG_TYPE
              (PAIR_TYPE (LIST_TYPE NUM)
                (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))))))
      (fun asm_conf perf progs => word_to_stack.compile asm_conf (decide perf) progs) word_to_stack_compile_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL --> WORDLANG_PROG_TYPE --> NUM --> NUM --> PAIR_TYPE (APP_LIST_TYPE NUM) NUM -->
   PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (APP_LIST_TYPE NUM) NUM))) compile_prog
    word_to_stack_compile_prog_v -/
theorem word_to_stack_compile_prog_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BOOL
        (Arrow WORDLANG_PROG_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)
                (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (APP_LIST_TYPE NUM) NUM))))))))
      (fun asm_conf perf p arg_count reg_count bitmaps =>
        compile_prog asm_conf (decide perf) p arg_count reg_count bitmaps)
      word_to_stack_compile_prog_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL --> WORDLANG_PROG_TYPE --> PAIR_TYPE (APP_LIST_TYPE NUM) NUM -->
   PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)) comp
    word_to_stack_comp_v -/
theorem word_to_stack_comp_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BOOL
        (Arrow WORDLANG_PROG_TYPE
          (Arrow (PAIR_TYPE (APP_LIST_TYPE NUM) NUM)
            (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
              (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE (APP_LIST_TYPE NUM) NUM))))))
      (fun conf perf a a_1 a_2 => comp conf (decide perf) a a_1 a_2) word_to_stack_comp_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE BOOL INT) --> NUM) chunk_to_bits word_to_stack_chunk_to_bits_v -/
theorem word_to_stack_chunk_to_bits_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE BOOL INT)) NUM chunk_to_bits word_to_stack_chunk_to_bits_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE BOOL INT) --> LIST_TYPE NUM) chunk_to_bitmap word_to_stack_chunk_to_bitmap_v -/
theorem word_to_stack_chunk_to_bitmap_v_thm :
    Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE BOOL INT)) (LIST_TYPE NUM)) chunk_to_bitmap word_to_stack_chunk_to_bitmap_v := by replayed

/- HOL4: (OPTION_TYPE NUM --> LIST_TYPE NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) -->
   PAIR_TYPE STACKLANG_PROG_TYPE (SUM_TYPE NUM NUM)) call_dest word_to_stack_call_dest_v -/
theorem word_to_stack_call_dest_v_thm :
    Arrow (OPTION_TYPE NUM)
      (Arrow (LIST_TYPE NUM)
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (PAIR_TYPE STACKLANG_PROG_TYPE (SUM_TYPE NUM NUM))))
      call_dest word_to_stack_call_dest_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM) bits_to_word word_to_stack_bits_to_word_v -/
theorem word_to_stack_bits_to_word_v_thm :
    Arrow (LIST_TYPE BOOL) NUM (fun a => bits_to_word (List.map (fun x => decide x) a)) word_to_stack_bits_to_word_v := by replayed

/- HOL4: (NUM --> NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE -->
   OPTION_TYPE WORDLANG_PROG_TYPE) try_if_hoist2 word_simp_try_if_hoist2_v -/
theorem word_simp_try_if_hoist2_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow WORDLANG_PROG_TYPE
          (Arrow WORDLANG_PROG_TYPE
            (Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE (OPTION_TYPE WORDLANG_PROG_TYPE))))))
      try_if_hoist2 word_simp_try_if_hoist2_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> OPTION_TYPE WORDLANG_PROG_TYPE) try_if_hoist1
    word_simp_try_if_hoist1_v -/
theorem word_simp_try_if_hoist1_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE (OPTION_TYPE WORDLANG_PROG_TYPE))) try_if_hoist1
      word_simp_try_if_hoist1_v := by replayed

/- HOL4: (LIST_TYPE WORDLANG_EXP_TYPE --> OPTION_TYPE (LIST_TYPE INT)) strip_const word_simp_strip_const_v -/
theorem word_simp_strip_const_v_thm :
    Arrow (LIST_TYPE WORDLANG_EXP_TYPE) (OPTION_TYPE (LIST_TYPE INT)) strip_const word_simp_strip_const_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) SmartSeq word_simp_smartseq_v -/
theorem word_simp_smartseq_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) SmartSeq word_simp_smartseq_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) simp_duplicate_if word_simp_simp_duplicate_if_v -/
theorem word_simp_simp_duplicate_if_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) simp_duplicate_if word_simp_simp_duplicate_if_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) Seq_assoc word_simp_seq_assoc_v -/
theorem word_simp_seq_assoc_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) Seq_assoc word_simp_seq_assoc_v := by replayed

/- HOL4: NUM rewrite_duplicate_if_max_reassoc word_simp_rewrite_duplicate_if_max_reassoc_v -/
theorem word_simp_rewrite_duplicate_if_max_reassoc_v_thm :
    NUM rewrite_duplicate_if_max_reassoc word_simp_rewrite_duplicate_if_max_reassoc_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) push_out_if word_simp_push_out_if_v -/
theorem word_simp_push_out_if_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE push_out_if word_simp_push_out_if_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE BOOL) push_out_if_aux word_simp_push_out_if_aux_v -/
theorem word_simp_push_out_if_aux_v_thm :
    Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE BOOL) push_out_if_aux word_simp_push_out_if_aux_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> BOOL) is_simple word_simp_is_simple_v -/
theorem word_simp_is_simple_v_thm : Arrow WORDLANG_PROG_TYPE BOOL is_simple word_simp_is_simple_v := by replayed

/- HOL4: (INT --> BOOL) is_gc_const word_simp_is_gc_const_v -/
theorem word_simp_is_gc_const_v_thm : Arrow INT BOOL is_gc_const word_simp_is_gc_const_v := by replayed

/- HOL4: (NUM --> INT --> INT) int_unsigned word_simp_int_unsigned_v -/
theorem word_simp_int_unsigned_v_thm : Arrow NUM (Arrow INT INT) int_unsigned word_simp_int_unsigned_v := by replayed

/- HOL4: (NUM --> INT --> INT) int_signed word_simp_int_signed_v -/
theorem word_simp_int_signed_v_thm : Arrow NUM (Arrow INT INT) int_signed word_simp_int_signed_v := by replayed

/- HOL4: (NUM --> SHIFT_TYPE --> INT --> INT --> OPTION_TYPE INT) int_sh word_simp_int_sh_v -/
theorem word_simp_int_sh_v_thm :
    Arrow NUM (Arrow SHIFT_TYPE (Arrow INT (Arrow INT (OPTION_TYPE INT)))) int_sh word_simp_int_sh_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> LIST_TYPE INT --> OPTION_TYPE INT) int_op word_simp_int_op_v -/
theorem word_simp_int_op_v_thm :
    Arrow ASM_BINOP_TYPE (Arrow (LIST_TYPE INT) (OPTION_TYPE INT)) int_op word_simp_int_op_v := by replayed

/- HOL4: (NUM --> ASM_CMP_TYPE --> INT --> INT --> BOOL) int_cmp word_simp_int_cmp_v -/
theorem word_simp_int_cmp_v_thm :
    Arrow NUM (Arrow ASM_CMP_TYPE (Arrow INT (Arrow INT BOOL))) int_cmp word_simp_int_cmp_v := by replayed

/- HOL4: (ASM_REG_IMM_TYPE --> SPTREE_SPT_TYPE INT --> OPTION_TYPE INT) get_var_imm_cs word_simp_get_var_imm_cs_v -/
theorem word_simp_get_var_imm_cs_v_thm :
    Arrow ASM_REG_IMM_TYPE (Arrow (SPTREE_SPT_TYPE INT) (OPTION_TYPE INT)) get_var_imm_cs word_simp_get_var_imm_cs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE INT --> LIST_TYPE NUM --> WORDLANG_PROG_TYPE) drop_consts word_simp_drop_consts_v -/
theorem word_simp_drop_consts_v_thm :
    Arrow (SPTREE_SPT_TYPE INT) (Arrow (LIST_TYPE NUM) WORDLANG_PROG_TYPE) drop_consts word_simp_drop_consts_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) dest_Seq word_simp_dest_seq_v -/
theorem word_simp_dest_seq_v_thm :
    Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) dest_Seq word_simp_dest_seq_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> NUM) dest_Raise_num word_simp_dest_raise_num_v -/
theorem word_simp_dest_raise_num_v_thm :
    Arrow WORDLANG_PROG_TYPE NUM dest_Raise_num word_simp_dest_raise_num_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE -->
   OPTION_TYPE
     (PAIR_TYPE ASM_CMP_TYPE
        (PAIR_TYPE NUM (PAIR_TYPE ASM_REG_IMM_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE))))) dest_If
    word_simp_dest_if_v -/
theorem word_simp_dest_if_v_thm :
    Arrow WORDLANG_PROG_TYPE
      (OPTION_TYPE
        (PAIR_TYPE ASM_CMP_TYPE
          (PAIR_TYPE NUM (PAIR_TYPE ASM_REG_IMM_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE)))))
      dest_If word_simp_dest_if_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) const_fp word_simp_const_fp_v -/
theorem word_simp_const_fp_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) const_fp word_simp_const_fp_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT)
    const_fp_move_cs word_simp_const_fp_move_cs_v -/
theorem word_simp_const_fp_move_cs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
      (Arrow (SPTREE_SPT_TYPE INT) (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))) const_fp_move_cs
      word_simp_const_fp_move_cs_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> SPTREE_SPT_TYPE INT --> PAIR_TYPE WORDLANG_PROG_TYPE (SPTREE_SPT_TYPE INT))
    const_fp_loop word_simp_const_fp_loop_v -/
theorem word_simp_const_fp_loop_v_thm :
    Arrow NUM
      (Arrow WORDLANG_PROG_TYPE (Arrow (SPTREE_SPT_TYPE INT) (PAIR_TYPE WORDLANG_PROG_TYPE (SPTREE_SPT_TYPE INT))))
      const_fp_loop word_simp_const_fp_loop_v := by replayed

/- HOL4: (NUM --> ASM_INST_TYPE --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT) const_fp_inst_cs word_simp_const_fp_inst_cs_v -/
theorem word_simp_const_fp_inst_cs_v_thm :
    Arrow NUM (Arrow ASM_INST_TYPE (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))) const_fp_inst_cs
      word_simp_const_fp_inst_cs_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM --> ASM_REG_IMM_TYPE --> SPTREE_SPT_TYPE INT --> PAIR_TYPE NUM ASM_REG_IMM_TYPE)
    const_fp_if_args word_simp_const_fp_if_args_v -/
theorem word_simp_const_fp_if_args_v_thm :
    Arrow ASM_CMP_TYPE (Arrow NUM (Arrow ASM_REG_IMM_TYPE (Arrow (SPTREE_SPT_TYPE INT) (PAIR_TYPE NUM ASM_REG_IMM_TYPE))))
      const_fp_if_args word_simp_const_fp_if_args_v := by replayed

/- HOL4: (NUM --> WORDLANG_EXP_TYPE --> SPTREE_SPT_TYPE INT --> WORDLANG_EXP_TYPE) const_fp_exp word_simp_const_fp_exp_v -/
theorem word_simp_const_fp_exp_v_thm :
    Arrow NUM (Arrow WORDLANG_EXP_TYPE (Arrow (SPTREE_SPT_TYPE INT) WORDLANG_EXP_TYPE)) const_fp_exp
      word_simp_const_fp_exp_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) compile_exp word_simp_compile_exp_v -/
theorem word_simp_compile_exp_v_thm :
    Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) compile_exp word_simp_compile_exp_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> BOOL) cmp_symmetric word_simp_cmp_symmetric_v -/
theorem word_simp_cmp_symmetric_v_thm : Arrow ASM_CMP_TYPE BOOL cmp_symmetric word_simp_cmp_symmetric_v := by replayed

/- HOL4: (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) --> SPTREE_SPT_TYPE UNIT_TYPE) all_names
    word_simp_all_names_v -/
theorem word_simp_all_names_v_thm :
    Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) (SPTREE_SPT_TYPE UNIT_TYPE) all_names
      word_simp_all_names_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) remove_must_terminate word_remove_remove_must_terminate_v -/
theorem word_remove_remove_must_terminate_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE remove_must_terminate word_remove_remove_must_terminate_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) three_to_two_reg word_inst_three_to_two_reg_v -/
theorem word_inst_three_to_two_reg_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE three_to_two_reg word_inst_three_to_two_reg_v := by replayed

/- HOL4: (BOOL --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) three_to_two_reg_prog word_inst_three_to_two_reg_prog_v -/
theorem word_inst_three_to_two_reg_prog_v_thm :
    Arrow BOOL (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE) three_to_two_reg_prog word_inst_three_to_two_reg_prog_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> INT) rm_const word_inst_rm_const_v -/
theorem word_inst_rm_const_v_thm : Arrow WORDLANG_EXP_TYPE INT rm_const word_inst_rm_const_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> INT --> LIST_TYPE WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) reduce_const word_inst_reduce_const_v -/
theorem word_inst_reduce_const_v_thm :
    Arrow ASM_BINOP_TYPE (Arrow INT (Arrow (LIST_TYPE WORDLANG_EXP_TYPE) WORDLANG_EXP_TYPE)) reduce_const
      word_inst_reduce_const_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> LIST_TYPE WORDLANG_EXP_TYPE --> LIST_TYPE WORDLANG_EXP_TYPE --> LIST_TYPE WORDLANG_EXP_TYPE)
    pull_ops word_inst_pull_ops_v -/
theorem word_inst_pull_ops_v_thm :
    Arrow ASM_BINOP_TYPE
      (Arrow (LIST_TYPE WORDLANG_EXP_TYPE) (Arrow (LIST_TYPE WORDLANG_EXP_TYPE) (LIST_TYPE WORDLANG_EXP_TYPE))) pull_ops
      word_inst_pull_ops_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) pull_exp word_inst_pull_exp_v -/
theorem word_inst_pull_exp_v_thm : Arrow WORDLANG_EXP_TYPE WORDLANG_EXP_TYPE pull_exp word_inst_pull_exp_v := by replayed

/- HOL4:  [.]
(Eq ASM_BINOP_TYPE v8 --> Eq (LIST_TYPE WORDLANG_EXP_TYPE) v7 --> WORDLANG_EXP_TYPE) optimize_consts
    word_inst_optimize_consts_v -/
theorem word_inst_optimize_consts_v_thm (v8 : binop) (v7 : List exp) :
    PRECONDITION (word_inst_optimize_consts_side v8 v7) →
      Arrow (ml_translator.Eq ASM_BINOP_TYPE v8)
        (Arrow (ml_translator.Eq (LIST_TYPE WORDLANG_EXP_TYPE) v7) WORDLANG_EXP_TYPE) optimize_consts
        word_inst_optimize_consts_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> WORDLANG_EXP_TYPE) op_consts word_inst_op_consts_v -/
theorem word_inst_op_consts_v_thm : Arrow ASM_BINOP_TYPE WORDLANG_EXP_TYPE op_consts word_inst_op_consts_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> BOOL) is_Lookup_CurrHeap word_inst_is_lookup_currheap_v -/
theorem word_inst_is_lookup_currheap_v_thm :
    Arrow WORDLANG_EXP_TYPE BOOL is_Lookup_CurrHeap word_inst_is_lookup_currheap_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> BOOL) is_const word_inst_is_const_v -/
theorem word_inst_is_const_v_thm : Arrow WORDLANG_EXP_TYPE BOOL is_const word_inst_is_const_v := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) inst_select
    word_inst_inst_select_v -/
theorem word_inst_inst_select_v_thm :
    Arrow NUM (Arrow ASM_ASM_CONFIG_TYPE (Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE))) inst_select
      word_inst_inst_select_v := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> NUM --> NUM --> WORDLANG_EXP_TYPE --> WORDLANG_PROG_TYPE) inst_select_exp
    word_inst_inst_select_exp_v -/
theorem word_inst_inst_select_exp_v_thm :
    Arrow NUM (Arrow ASM_ASM_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow WORDLANG_EXP_TYPE WORDLANG_PROG_TYPE))))
      inst_select_exp word_inst_inst_select_exp_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) flatten_exp word_inst_flatten_exp_v -/
theorem word_inst_flatten_exp_v_thm :
    Arrow WORDLANG_EXP_TYPE WORDLANG_EXP_TYPE flatten_exp word_inst_flatten_exp_v := by replayed

/- HOL4: (LIST_TYPE WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) convert_sub word_inst_convert_sub_v -/
theorem word_inst_convert_sub_v_thm :
    Arrow (LIST_TYPE WORDLANG_EXP_TYPE) WORDLANG_EXP_TYPE convert_sub word_inst_convert_sub_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> ASM_INST_TYPE --> PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) word_cseInst
    word_cse_word_cseinst_v -/
theorem word_cse_word_cseinst_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow ASM_INST_TYPE (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE))
      word_cseInst word_cse_word_cseinst_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> WORDLANG_PROG_TYPE --> PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) word_cse
    word_cse_word_cse_v -/
theorem word_cse_word_cse_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE))
      word_cse word_cse_word_cse_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) word_common_subexp_elim word_cse_word_common_subexp_elim_v -/
theorem word_cse_word_common_subexp_elim_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE word_common_subexp_elim word_cse_word_common_subexp_elim_v := by replayed

/- HOL4: (SHIFT_TYPE --> NUM) shiftToNum word_cse_shifttonum_v -/
theorem word_cse_shifttonum_v_thm : Arrow SHIFT_TYPE NUM shiftToNum word_cse_shifttonum_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> LIST_TYPE NUM --> WORD_CSE_KNOWLEDGE_TYPE) register_reads word_cse_register_reads_v -/
theorem word_cse_register_reads_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow (LIST_TYPE NUM) WORD_CSE_KNOWLEDGE_TYPE) register_reads word_cse_register_reads_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> WORD_CSE_KNOWLEDGE_TYPE) register_read word_cse_register_read_v -/
theorem word_cse_register_read_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow NUM WORD_CSE_KNOWLEDGE_TYPE) register_read word_cse_register_read_v := by replayed

/- HOL4: (ASM_REG_IMM_TYPE --> LIST_TYPE NUM) regImmToNumList word_cse_regimmtonumlist_v -/
theorem word_cse_regimmtonumlist_v_thm :
    Arrow ASM_REG_IMM_TYPE (LIST_TYPE NUM) regImmToNumList word_cse_regimmtonumlist_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> SPTREE_SPT_TYPE NUM) knowledge_to_latest word_cse_recordtypeknowledgeseldefto_latest_v -/
theorem word_cse_recordtypeknowledgeseldefto_latest_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (SPTREE_SPT_TYPE NUM) word_cse.recordtype.knowledge.seldef.to_latest
      word_cse_recordtypeknowledgeseldefto_latest_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> WORD_CSE_KNOWLEDGE_TYPE --> WORD_CSE_KNOWLEDGE_TYPE) to_latest_fupd
    word_cse_recordtypeknowledgeseldefto_latest_fupd_v -/
theorem word_cse_recordtypeknowledgeseldefto_latest_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE)
      word_cse.recordtype.knowledge.seldef.to_latest_fupd word_cse_recordtypeknowledgeseldefto_latest_fupd_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> SPTREE_SPT_TYPE NUM) knowledge_to_canonical
    word_cse_recordtypeknowledgeseldefto_canonical_v -/
theorem word_cse_recordtypeknowledgeseldefto_canonical_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (SPTREE_SPT_TYPE NUM) word_cse.recordtype.knowledge.seldef.to_canonical
      word_cse_recordtypeknowledgeseldefto_canonical_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> WORD_CSE_KNOWLEDGE_TYPE --> WORD_CSE_KNOWLEDGE_TYPE)
    to_canonical_fupd word_cse_recordtypeknowledgeseldefto_canonical_fupd_v -/
theorem word_cse_recordtypeknowledgeseldefto_canonical_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE)
      word_cse.recordtype.knowledge.seldef.to_canonical_fupd word_cse_recordtypeknowledgeseldefto_canonical_fupd_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) knowledge_loads_mem
    word_cse_recordtypeknowledgeseldefloads_mem_v -/
theorem word_cse_recordtypeknowledgeseldefloads_mem_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) word_cse.recordtype.knowledge.seldef.loads_mem
      word_cse_recordtypeknowledgeseldefloads_mem_v := by replayed

/- HOL4: ((BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM --> BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) --> WORD_CSE_KNOWLEDGE_TYPE -->
   WORD_CSE_KNOWLEDGE_TYPE) loads_mem_fupd word_cse_recordtypeknowledgeseldefloads_mem_fupd_v -/
theorem word_cse_recordtypeknowledgeseldefloads_mem_fupd_v_thm :
    Arrow (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM))
      (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE) word_cse.recordtype.knowledge.seldef.loads_mem_fupd
      word_cse_recordtypeknowledgeseldefloads_mem_fupd_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) knowledge_instrs_mem
    word_cse_recordtypeknowledgeseldefinstrs_mem_v -/
theorem word_cse_recordtypeknowledgeseldefinstrs_mem_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) word_cse.recordtype.knowledge.seldef.instrs_mem
      word_cse_recordtypeknowledgeseldefinstrs_mem_v := by replayed

/- HOL4: ((BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM --> BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) --> WORD_CSE_KNOWLEDGE_TYPE -->
   WORD_CSE_KNOWLEDGE_TYPE) instrs_mem_fupd word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v -/
theorem word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v_thm :
    Arrow (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM) (BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM))
      (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE) word_cse.recordtype.knowledge.seldef.instrs_mem_fupd
      word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) knowledge_gets_mem
    word_cse_recordtypeknowledgeseldefgets_mem_v -/
theorem word_cse_recordtypeknowledgeseldefgets_mem_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM))
      word_cse.recordtype.knowledge.seldef.gets_mem word_cse_recordtypeknowledgeseldefgets_mem_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) -->
   WORD_CSE_KNOWLEDGE_TYPE --> WORD_CSE_KNOWLEDGE_TYPE) gets_mem_fupd word_cse_recordtypeknowledgeseldefgets_mem_fupd_v -/
theorem word_cse_recordtypeknowledgeseldefgets_mem_fupd_v_thm :
    Arrow
      (Arrow (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)))
      (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE) word_cse.recordtype.knowledge.seldef.gets_mem_fupd
      word_cse_recordtypeknowledgeseldefgets_mem_fupd_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> NUM --> LIST_TYPE NUM) OpCurrHeapToNumList word_cse_opcurrheaptonumlist_v -/
theorem word_cse_opcurrheaptonumlist_v_thm :
    Arrow ASM_BINOP_TYPE (Arrow NUM (LIST_TYPE NUM)) OpCurrHeapToNumList word_cse_opcurrheaptonumlist_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> WORD_CSE_KNOWLEDGE_TYPE --> WORD_CSE_KNOWLEDGE_TYPE) merge_data word_cse_merge_data_v -/
theorem word_cse_merge_data_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow WORD_CSE_KNOWLEDGE_TYPE WORD_CSE_KNOWLEDGE_TYPE) merge_data word_cse_merge_data_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> NUM) memOpToNum word_cse_memoptonum_v -/
theorem word_cse_memoptonum_v_thm : Arrow ASM_MEMOP_TYPE NUM memOpToNum word_cse_memoptonum_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) map_insert word_cse_map_insert_v -/
theorem word_cse_map_insert_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) map_insert word_cse_map_insert_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> NUM --> INT --> LIST_TYPE NUM) loadToNumList word_cse_loadtonumlist_v -/
theorem word_cse_loadtonumlist_v_thm :
    Arrow ASM_MEMOP_TYPE (Arrow NUM (Arrow INT (LIST_TYPE NUM))) loadToNumList word_cse_loadtonumlist_v := by replayed

/- HOL4: (LIST_TYPE NUM --> LIST_TYPE NUM --> ORDERING_TYPE) listCmp word_cse_listcmp_v -/
theorem word_cse_listcmp_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) ORDERING_TYPE) listCmp word_cse_listcmp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> BOOL) keep_data word_cse_keep_data_v -/
theorem word_cse_keep_data_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM BOOL) keep_data word_cse_keep_data_v := by replayed

/- HOL4: (ASM_MEMOP_TYPE --> BOOL) is_store word_cse_is_store_v -/
theorem word_cse_is_store_v_thm : Arrow ASM_MEMOP_TYPE BOOL is_store word_cse_is_store_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> LIST_TYPE NUM --> WORD_CSE_KNOWLEDGE_TYPE) invalidate_regs word_cse_invalidate_regs_v -/
theorem word_cse_invalidate_regs_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow (LIST_TYPE NUM) WORD_CSE_KNOWLEDGE_TYPE) invalidate_regs
      word_cse_invalidate_regs_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> WORD_CSE_KNOWLEDGE_TYPE) invalidate_data word_cse_invalidate_data_v -/
theorem word_cse_invalidate_data_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow NUM WORD_CSE_KNOWLEDGE_TYPE) invalidate_data word_cse_invalidate_data_v := by replayed

/- HOL4: (INT --> NUM) intToNum word_cse_inttonum_v -/
theorem word_cse_inttonum_v_thm : Arrow INT NUM intToNum word_cse_inttonum_v := by replayed

/- HOL4: (ASM_INST_TYPE --> LIST_TYPE NUM) instToNumList word_cse_insttonumlist_v -/
theorem word_cse_insttonumlist_v_thm :
    Arrow ASM_INST_TYPE (LIST_TYPE NUM) instToNumList word_cse_insttonumlist_v := by replayed

/- HOL4: (ASM_FP_TYPE --> LIST_TYPE NUM) fpWrites word_cse_fpwrites_v -/
theorem word_cse_fpwrites_v_thm : Arrow ASM_FP_TYPE (LIST_TYPE NUM) fpWrites word_cse_fpwrites_v := by replayed

/- HOL4: (ASM_FP_TYPE --> LIST_TYPE NUM) fpToNumList word_cse_fptonumlist_v -/
theorem word_cse_fptonumlist_v_thm : Arrow ASM_FP_TYPE (LIST_TYPE NUM) fpToNumList word_cse_fptonumlist_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> NUM) firstRegOfArith word_cse_firstregofarith_v -/
theorem word_cse_firstregofarith_v_thm : Arrow ASM_ARITH_TYPE NUM firstRegOfArith word_cse_firstregofarith_v := by replayed

/- HOL4: WORD_CSE_KNOWLEDGE_TYPE empty_data word_cse_empty_data_v -/
theorem word_cse_empty_data_v_thm : WORD_CSE_KNOWLEDGE_TYPE empty_data word_cse_empty_data_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> OPTION_TYPE NUM) dest_Var word_cse_dest_var_v -/
theorem word_cse_dest_var_v_thm : Arrow WORDLANG_EXP_TYPE (OPTION_TYPE NUM) dest_Var word_cse_dest_var_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> NUM) canonicalRegs word_cse_canonicalregs_v -/
theorem word_cse_canonicalregs_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow NUM NUM) canonicalRegs word_cse_canonicalregs_v := by replayed

/- HOL4: (NUM --> WORD_CSE_KNOWLEDGE_TYPE --> NUM --> NUM) canonicalRegs' word_cse_canonicalregs'_v -/
theorem word_cse_canonicalregs'_v_thm :
    Arrow NUM (Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow NUM NUM)) canonicalRegs' word_cse_canonicalregs'_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) --> WORD_CSE_KNOWLEDGE_TYPE) canonicalMoveRegs
    word_cse_canonicalmoveregs_v -/
theorem word_cse_canonicalmoveregs_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) WORD_CSE_KNOWLEDGE_TYPE) canonicalMoveRegs
      word_cse_canonicalmoveregs_v := by replayed

/- HOL4: (NUM --> WORD_CSE_KNOWLEDGE_TYPE --> ASM_REG_IMM_TYPE --> ASM_REG_IMM_TYPE) canonicalImmReg'
    word_cse_canonicalimmreg'_v -/
theorem word_cse_canonicalimmreg'_v_thm :
    Arrow NUM (Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow ASM_REG_IMM_TYPE ASM_REG_IMM_TYPE)) canonicalImmReg'
      word_cse_canonicalimmreg'_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> ASM_ARITH_TYPE --> ASM_ARITH_TYPE) canonicalArith word_cse_canonicalarith_v -/
theorem word_cse_canonicalarith_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow ASM_ARITH_TYPE ASM_ARITH_TYPE) canonicalArith word_cse_canonicalarith_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> BOOL) can_mem_arith word_cse_can_mem_arith_v -/
theorem word_cse_can_mem_arith_v_thm : Arrow ASM_ARITH_TYPE BOOL can_mem_arith word_cse_can_mem_arith_v := by replayed

/- HOL4:  [.]
(BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
    bm_inter_eq word_cse_bm_inter_eq_v -/
theorem word_cse_bm_inter_eq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
        (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)) bm_inter_eq
        word_cse_bm_inter_eq_v := by replayed

/- HOL4:  [.]
(BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a -->
   BALANCED_MAP_TYPE (LIST_TYPE NUM) a --> BALANCED_MAP_TYPE (LIST_TYPE NUM) a) bm_inter_eq_acc
    word_cse_bm_inter_eq_acc_v -/
theorem word_cse_bm_inter_eq_acc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
        (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)
          (Arrow (BALANCED_MAP_TYPE (LIST_TYPE NUM) a) (BALANCED_MAP_TYPE (LIST_TYPE NUM) a)))
        bm_inter_eq_acc word_cse_bm_inter_eq_acc_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> LIST_TYPE NUM) arithWrites word_cse_arithwrites_v -/
theorem word_cse_arithwrites_v_thm : Arrow ASM_ARITH_TYPE (LIST_TYPE NUM) arithWrites word_cse_arithwrites_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> LIST_TYPE NUM) arithToNumList word_cse_arithtonumlist_v -/
theorem word_cse_arithtonumlist_v_thm :
    Arrow ASM_ARITH_TYPE (LIST_TYPE NUM) arithToNumList word_cse_arithtonumlist_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> LIST_TYPE NUM) arithReads word_cse_arithreads_v -/
theorem word_cse_arithreads_v_thm : Arrow ASM_ARITH_TYPE (LIST_TYPE NUM) arithReads word_cse_arithreads_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> NUM) arithOpToNum word_cse_arithoptonum_v -/
theorem word_cse_arithoptonum_v_thm : Arrow ASM_BINOP_TYPE NUM arithOpToNum word_cse_arithoptonum_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> LIST_TYPE NUM --> WORDLANG_PROG_TYPE -->
   PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) add_to_load_aux word_cse_add_to_load_aux_v -/
theorem word_cse_add_to_load_aux_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE
      (Arrow NUM
        (Arrow (LIST_TYPE NUM) (Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE))))
      add_to_load_aux word_cse_add_to_load_aux_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> ASM_INST_TYPE --> ASM_INST_TYPE -->
   PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) add_to_data word_cse_add_to_data_v -/
theorem word_cse_add_to_data_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE
      (Arrow NUM (Arrow ASM_INST_TYPE (Arrow ASM_INST_TYPE (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE))))
      add_to_data word_cse_add_to_data_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> INT --> PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) add_to_data_const
    word_cse_add_to_data_const_v -/
theorem word_cse_add_to_data_const_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE (Arrow NUM (Arrow INT (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE)))
      add_to_data_const word_cse_add_to_data_const_v := by replayed

/- HOL4: (WORD_CSE_KNOWLEDGE_TYPE --> NUM --> LIST_TYPE NUM --> WORDLANG_PROG_TYPE -->
   PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE) add_to_data_aux word_cse_add_to_data_aux_v -/
theorem word_cse_add_to_data_aux_v_thm :
    Arrow WORD_CSE_KNOWLEDGE_TYPE
      (Arrow NUM
        (Arrow (LIST_TYPE NUM) (Arrow WORDLANG_PROG_TYPE (PAIR_TYPE WORD_CSE_KNOWLEDGE_TYPE WORDLANG_PROG_TYPE))))
      add_to_data_aux word_cse_add_to_data_aux_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> STACKLANG_STORE_NAME_TYPE --> NUM --> WORD_COPY_COPY_STATE_TYPE) set_store_eq
    word_copy_set_store_eq_v -/
theorem word_copy_set_store_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow STACKLANG_STORE_NAME_TYPE (Arrow NUM WORD_COPY_COPY_STATE_TYPE)) set_store_eq
      word_copy_set_store_eq_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> NUM --> NUM --> WORD_COPY_COPY_STATE_TYPE) set_eq word_copy_set_eq_v -/
theorem word_copy_set_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow NUM (Arrow NUM WORD_COPY_COPY_STATE_TYPE)) set_eq word_copy_set_eq_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> LIST_TYPE NUM --> WORD_COPY_COPY_STATE_TYPE) remove_eqs word_copy_remove_eqs_v -/
theorem word_copy_remove_eqs_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow (LIST_TYPE NUM) WORD_COPY_COPY_STATE_TYPE) remove_eqs word_copy_remove_eqs_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> NUM --> WORD_COPY_COPY_STATE_TYPE) remove_eq word_copy_remove_eq_v -/
theorem word_copy_remove_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow NUM WORD_COPY_COPY_STATE_TYPE) remove_eq word_copy_remove_eq_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> SPTREE_SPT_TYPE NUM) copy_state_to_eq word_copy_recordtypecopy_stateseldefto_eq_v -/
theorem word_copy_recordtypecopy_stateseldefto_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (SPTREE_SPT_TYPE NUM) word_copy.recordtype.copy_state.seldef.to_eq
      word_copy_recordtypecopy_stateseldefto_eq_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE) to_eq_fupd
    word_copy_recordtypecopy_stateseldefto_eq_fupd_v -/
theorem word_copy_recordtypecopy_stateseldefto_eq_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow WORD_COPY_COPY_STATE_TYPE WORD_COPY_COPY_STATE_TYPE)
      word_copy.recordtype.copy_state.seldef.to_eq_fupd word_copy_recordtypecopy_stateseldefto_eq_fupd_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) copy_state_store_to_eq
    word_copy_recordtypecopy_stateseldefstore_to_eq_v -/
theorem word_copy_recordtypecopy_stateseldefstore_to_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM))
      word_copy.recordtype.copy_state.seldef.store_to_eq word_copy_recordtypecopy_stateseldefstore_to_eq_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) -->
   WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE) store_to_eq_fupd
    word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v -/
theorem word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v_thm :
    Arrow
      (Arrow (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)) (LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM)))
      (Arrow WORD_COPY_COPY_STATE_TYPE WORD_COPY_COPY_STATE_TYPE) word_copy.recordtype.copy_state.seldef.store_to_eq_fupd
      word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> NUM) copy_state_next word_copy_recordtypecopy_stateseldefnext_v -/
theorem word_copy_recordtypecopy_stateseldefnext_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE NUM word_copy.recordtype.copy_state.seldef.next
      word_copy_recordtypecopy_stateseldefnext_v := by replayed

/- HOL4: ((NUM --> NUM) --> WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE) next_fupd
    word_copy_recordtypecopy_stateseldefnext_fupd_v -/
theorem word_copy_recordtypecopy_stateseldefnext_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow WORD_COPY_COPY_STATE_TYPE WORD_COPY_COPY_STATE_TYPE)
      word_copy.recordtype.copy_state.seldef.next_fupd word_copy_recordtypecopy_stateseldefnext_fupd_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> SPTREE_SPT_TYPE NUM) copy_state_from_eq word_copy_recordtypecopy_stateseldeffrom_eq_v -/
theorem word_copy_recordtypecopy_stateseldeffrom_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (SPTREE_SPT_TYPE NUM) word_copy.recordtype.copy_state.seldef.from_eq
      word_copy_recordtypecopy_stateseldeffrom_eq_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE)
    from_eq_fupd word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v -/
theorem word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM)) (Arrow WORD_COPY_COPY_STATE_TYPE WORD_COPY_COPY_STATE_TYPE)
      word_copy.recordtype.copy_state.seldef.from_eq_fupd word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE --> WORD_COPY_COPY_STATE_TYPE) merge_eqs
    word_copy_merge_eqs_v -/
theorem word_copy_merge_eqs_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow WORD_COPY_COPY_STATE_TYPE WORD_COPY_COPY_STATE_TYPE) merge_eqs
      word_copy_merge_eqs_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> STACKLANG_STORE_NAME_TYPE --> OPTION_TYPE NUM) lookup_store_eq
    word_copy_lookup_store_eq_v -/
theorem word_copy_lookup_store_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow STACKLANG_STORE_NAME_TYPE (OPTION_TYPE NUM)) lookup_store_eq
      word_copy_lookup_store_eq_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> NUM --> NUM) lookup_eq word_copy_lookup_eq_v -/
theorem word_copy_lookup_eq_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow NUM NUM) lookup_eq word_copy_lookup_eq_v := by replayed

/- HOL4: (WORD_COPY_COPY_STATE_TYPE --> ASM_REG_IMM_TYPE --> ASM_REG_IMM_TYPE) lookup_eq_imm word_copy_lookup_eq_imm_v -/
theorem word_copy_lookup_eq_imm_v_thm :
    Arrow WORD_COPY_COPY_STATE_TYPE (Arrow ASM_REG_IMM_TYPE ASM_REG_IMM_TYPE) lookup_eq_imm word_copy_lookup_eq_imm_v := by replayed

/- HOL4: WORD_COPY_COPY_STATE_TYPE empty_eq word_copy_empty_eq_v -/
theorem word_copy_empty_eq_v_thm : WORD_COPY_COPY_STATE_TYPE empty_eq word_copy_empty_eq_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) copy_prop word_copy_copy_prop_v -/
theorem word_copy_copy_prop_v_thm :
    Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE copy_prop word_copy_copy_prop_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> WORD_COPY_COPY_STATE_TYPE --> WORDLANG_EXP_TYPE) copy_prop_share word_copy_copy_prop_share_v -/
theorem word_copy_copy_prop_share_v_thm :
    Arrow WORDLANG_EXP_TYPE (Arrow WORD_COPY_COPY_STATE_TYPE WORDLANG_EXP_TYPE) copy_prop_share
      word_copy_copy_prop_share_v := by replayed

/- HOL4: (WORDLANG_PROG_TYPE --> WORD_COPY_COPY_STATE_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE WORD_COPY_COPY_STATE_TYPE)
    copy_prop_prog word_copy_copy_prop_prog_v -/
theorem word_copy_copy_prop_prog_v_thm :
    Arrow WORDLANG_PROG_TYPE (Arrow WORD_COPY_COPY_STATE_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE WORD_COPY_COPY_STATE_TYPE))
      copy_prop_prog word_copy_copy_prop_prog_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> WORD_COPY_COPY_STATE_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) WORD_COPY_COPY_STATE_TYPE) copy_prop_move word_copy_copy_prop_move_v -/
theorem word_copy_copy_prop_move_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
      (Arrow WORD_COPY_COPY_STATE_TYPE (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) WORD_COPY_COPY_STATE_TYPE))
      copy_prop_move word_copy_copy_prop_move_v := by replayed

/- HOL4: (ASM_INST_TYPE --> WORD_COPY_COPY_STATE_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE WORD_COPY_COPY_STATE_TYPE)
    copy_prop_inst word_copy_copy_prop_inst_v -/
theorem word_copy_copy_prop_inst_v_thm :
    Arrow ASM_INST_TYPE (Arrow WORD_COPY_COPY_STATE_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE WORD_COPY_COPY_STATE_TYPE))
      copy_prop_inst word_copy_copy_prop_inst_v := by replayed

/- HOL4: (NUM --> NUM --> ASM_ASM_CONFIG_TYPE --> NUM --> NUM --> WORDLANG_PROG_TYPE --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) -->
   WORDLANG_PROG_TYPE) word_alloc word_alloc_word_alloc_v -/
theorem word_alloc_word_alloc_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow ASM_ASM_CONFIG_TYPE
          (Arrow NUM
            (Arrow NUM (Arrow WORDLANG_PROG_TYPE (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) WORDLANG_PROG_TYPE))))))
      word_alloc word_alloc_word_alloc_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> NUM) total_colour word_alloc_total_colour_v -/
theorem word_alloc_total_colour_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM) total_colour word_alloc_total_colour_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE a --> WORDLANG_PROG_TYPE) ssa_reconcile
    word_alloc_ssa_reconcile_v -/
theorem word_alloc_ssa_reconcile_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow (SPTREE_SPT_TYPE NUM) (Arrow (SPTREE_SPT_TYPE a) WORDLANG_PROG_TYPE)) ssa_reconcile
      word_alloc_ssa_reconcile_v := by replayed

end from_wordProg
