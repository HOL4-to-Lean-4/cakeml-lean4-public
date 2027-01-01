import CakeML.Prelude.M19Library
import CakeML.Aux.M19Hand.DerefBit
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMemProofDefs
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Replay.ReplayedByKernel
import CakeML.Replay.DataToWordAssignMemProofs32
import CakeML.Hol4.Easy
import CakeML.Hol4.Ints
import CakeML.Hol4.Nums
import CakeML.Hol4.Trees
import CakeML.Hol4.Words
import CakeML.Hol4.Sets

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
hol4_ancestors «data_to_word_assign_commonProof» «wordConvs» «word_simpProof» «word_gcFunctions» «gc_shared» «word_bignumProof» «wordLang» «word_bignum» «backendProps» «alignment» «semanticsProps» «set_sep» «While» «wordProps» «dataProps» «int_bitwise» «data_to_word» «dataSem» «data_to_word_gcProof» «data_to_word_memoryProof» «backend_common» «wordSem» «reg_alloc» «alist» «word_simp» «mllist» «integer_word» «words» «finite_map» «mc_multiword» «tailrec» «ast» «stackLang» «misc» «semanticPrimitives» «typeSound» «lprefix_lub» «semantics» «evaluateProps» «evaluate» «asm» «dataLang» «multiword» «word_to_word» «word_depth» «bvlSem» «data_space» «data_live» «data_simp» «gen_gc_partial» «copying_gc» «gen_gc» «labSem» «gc_combined» «mlstring» «sptree» «fpSem» «ffi» «machine_ieee» «ml_monadBase» «state_transformer» «mergesort» «sorting» «indexedLists» «toto» «namespace» «integer» «string» «bit» «comparison» «relation» «pair» «option» «llist» «rich_list» «pred_set» «list» «container» «combin» «byte» «bag» «bitstring» «arithmetic» «blast» «address» «path» «res_quan» «typeSoundInvariants» «typeSysProps» «weakening» «semanticPrimitivesProps» «namespaceProps» «typeSystem» «primSemEnv» «primTypes» «cmlPtreeConversion» «lexer_fun» «closLang» «qualified» «word_inst» «word_copy» «word_unreach» «word_cse» «word_remove» «word_alloc» «clos_to_bvl» «closSem» «bvl» «labLang» «targetSem» «tokenUtils» «gram» «ASCIInumbers» «tokens» «location» «balanced_map» «linear_scan» «bvl_jump» «clos_mti» «clos_call» «clos_known» «clos_number» «clos_annotate» «flatLang» «asmProps» «lab_to_target» «grammar» «db_vars» «clos_op» «clos_fvs» «clos_letop» «clos_ticks» «asmSem» «lab_filter»
hol4_simps «db_vars».«mk_Union_Empty» «db_vars».«has_var_def» «db_vars».«has_var_mk_Union» «db_vars».«has_var_list_mk_Union» «db_vars».«has_var_vars_flatten» «lab_to_target».«compile_shmem_def» «lab_to_target».«sec_ok_light_def» «lab_to_target».«zero_labs_acc_of_def» «asmProps».«upd_pc_simps» «asmProps».«binop_upd_consts» «asmProps».«arith_upd_consts» «asmProps».«fp_upd_consts» «asmProps».«asm_consts» «flatLang».«encode_ctor_tag_small» «clos_annotate».«HD_shift» «clos_known».«merge_def» «clos_mti».«compile_nil» «gram».«isLongModidT_def» «tokenUtils».«isInt_def» «tokenUtils».«isString_def» «tokenUtils».«isAlphaT_def» «tokenUtils».«isSymbolT_def» «tokenUtils».«isAlphaSym_def» «tokenUtils».«isTyvarT_def» «tokenUtils».«isWhitespaceT_def» «tokenUtils».«isCharT_def» «tokenUtils».«isWordT_def» «tokenUtils».«isLongidT_def» «tokenUtils».«destLongidT_def» «tokenUtils».«destLongidT_EQ_SOME» «tokenUtils».«destTyvarPT_def» «tokenUtils».«destLf_def» «tokenUtils».«destTOK_def» «tokenUtils».«destAlphaT_def» «tokenUtils».«destAlphaT_EQ_SOME» «tokenUtils».«destSymbolT_def» «tokenUtils».«destSymbolT_EQ_SOME» «tokenUtils».«destIntT_def» «tokenUtils».«destCharT_def» «tokenUtils».«destStringT_def» «tokenUtils».«destWordT_def» «tokenUtils».«destFFIT_def» «tokenUtils».«destREPLIDT_def» «labLang».«Section_num_def» «labLang».«Section_lines_def» «labLang».«Section_metadata_def» «closSem».«opw_lookup_def» «closSem».«exp_alt_size_def» «closSem».«exp3_alt_size» «closSem».«evaluate_app_NIL» «clos_to_bvl».«partial_app_tag_neq_closure_tag» «clos_to_bvl».«clos_tag_shift_nil_tag» «clos_to_bvl».«clos_tag_shift_cons_tag» «clos_to_bvl».«compile_op_def» «clos_to_bvl».«mk_const_def» «clos_to_bvl».«mk_label_def» «clos_to_bvl».«mk_el_def» «word_alloc».«apply_nummap_key_def» «word_alloc».«apply_colour_exp_def» «word_alloc».«apply_colour_imm_def» «word_alloc».«apply_colour_inst_def» «word_alloc».«apply_colour_def» «lexer_fun».«read_while_EMPTY» «cmlPtreeConversion».«destFFIop_def» «cmlPtreeConversion».«ptree_ModPath_LongidT» «typeSystem».«t_of_def» «typeSystem».«supported_test_def» «typeSystem».«supported_arith_def» «typeSystem».«supported_conversion_def» «namespaceProps».«mk_id_11» «namespaceProps».«id_to_mods_mk_id» «namespaceProps».«id_to_namemods_mk_id» «namespaceProps».«nsLookup_nsEmpty» «namespaceProps».«nsLookupMod_nsEmpty» «namespaceProps».«nsOpen_nil» «namespaceProps».«nsOpen_cons» «namespaceProps».«nsAppend_nsEmpty» «namespaceProps».«alist_to_ns_nil» «namespaceProps».«nsSub_nsEmpty» «namespaceProps».«nsAll_nsEmpty» «namespaceProps».«nsAll2_nsEmpty» «namespaceProps».«nsDom_nsEmpty» «namespaceProps».«nsDomMod_nsEmpty» «namespaceProps».«nsMap_nsEmpty» «namespaceProps».«nsBind_nsEmpty» «namespaceProps».«alist_to_ns_cons» «namespaceProps».«nsAppend_nsBind» «namespaceProps».«nsAppend_alist_to_ns» «namespaceProps».«nsAppend_assoc» «namespaceProps».«nsLookup_nsBind» «namespaceProps».«nsAppend_nsSing» «namespaceProps».«nsLookup_nsSing» «namespaceProps».«nsAll_nsSing» «namespaceProps».«nsAll2_nsSing» «namespaceProps».«nsMap_nsSing» «namespaceProps».«nsLookupMod_nsSing» «namespaceProps».«nsBind_11» «namespaceProps».«nsDom_nsBind» «namespaceProps».«nsDom_nsSing» «namespaceProps».«nsDomMod_nsBind» «namespaceProps».«nsDomMod_nsSing» «namespaceProps».«nsLookupMod_alist_to_ns» «namespaceProps».«alist_to_ns_11» «namespaceProps».«nsDom_alist_to_ns» «namespaceProps».«nsLookup_nsLift_append» «namespaceProps».«nsDom_nsAppend_alist» «namespaceProps».«eALL_T» «namespaceProps».«nsAll_nsLift» «namespaceProps».«nsAll2_nsLift» «namespaceProps».«nsMap_alist_to_ns» «namespaceProps».«nsMap_I» «namespaceProps».«nsDomMod_alist_to_ns» «semanticPrimitivesProps».«with_same_v» «semanticPrimitivesProps».«unchanged_env» «semanticPrimitivesProps».«Boolv_11» «semanticPrimitivesProps».«extend_dec_env_assoc» «semanticPrimitivesProps».«shift_lookup_def» «semanticPrimitivesProps».«do_shift_def» «semanticPrimitivesProps».«do_word_op_def» «semanticPrimitivesProps».«do_word_to_int_def» «semanticPrimitivesProps».«do_word_from_int_def» «semanticPrimitivesProps».«lit_same_type_refl» «semanticPrimitivesProps».«map_error_result_def» «semanticPrimitivesProps».«map_error_result_Rtype_error» «semanticPrimitivesProps».«map_error_result_I» «semanticPrimitivesProps».«map_result_def» «semanticPrimitivesProps».«map_result_Rval» «semanticPrimitivesProps».«map_result_Rerr» «semanticPrimitivesProps».«exc_rel_def» «semanticPrimitivesProps».«exc_rel_raise1» «semanticPrimitivesProps».«exc_rel_raise2» «semanticPrimitivesProps».«exc_rel_type_error1» «semanticPrimitivesProps».«exc_rel_type_error2» «semanticPrimitivesProps».«exc_rel_refl» «semanticPrimitivesProps».«result_rel_def» «semanticPrimitivesProps».«result_rel_Rval» «semanticPrimitivesProps».«result_rel_Rerr1» «semanticPrimitivesProps».«result_rel_Rerr2» «semanticPrimitivesProps».«result_rel_refl» «semanticPrimitivesProps».«every_error_result_def» «semanticPrimitivesProps».«every_result_def» «semanticPrimitivesProps».«map_sv_def» «semanticPrimitivesProps».«dest_Refv_def» «semanticPrimitivesProps».«is_Refv_def» «semanticPrimitivesProps».«sv_every_def» «semanticPrimitivesProps».«sv_rel_def» «semanticPrimitivesProps».«sv_rel_refl» «semanticPrimitivesProps».«store_v_vs_def» «semanticPrimitivesProps».«map_match_def» «semanticPrimitivesProps».«ctors_of_tdef_def» «semanticPrimitivesProps».«ctors_of_dec_def» «semanticPrimitivesProps».«FV_def» «semanticPrimitivesProps».«FV_dec_def» «semanticPrimitivesProps».«nat_to_v_11» «weakening».«weak_ns_mods_refl» «typeSysProps».«unchanged_tenv» «typeSysProps».«union_decls_assoc» «typeSysProps».«union_decls_mods» «typeSysProps».«union_decls_empty» «typeSysProps».«extend_dec_tenv_assoc» «typeSysProps».«tenv_val_ok_nsEmpty» «typeSysProps».«tenv_ctor_ok_nsEmpty» «typeSysProps».«tenv_abbrev_ok_nsEmpty» «typeSysProps».«tenv_ok_empty» «typeSysProps».«tenv_ctor_ok_merge» «typeSysProps».«bind_tvar_rewrites» «typeSysProps».«bind_tvar0» «typeSysProps».«num_tvs_bind_var_list» «typeSysProps».«num_tvs_db_merge» «typeSysProps».«num_tvs_deBruijn_subst_tenvE» «typeSysProps».«type_ds_empty» «typeSysProps».«type_ds_sing» «typeSysProps».«type_prog_empty» «typeSysProps».«type_prog_sing» «typeSysProps».«tenv_names_def» «mlstring».«strlen_def» «mlstring».«strsub_def» «mlstring».«concat_nil» «mlstring».«explode_aux_def» «mlstring».«explode_thm» «mlstring».«explode_implode» «mlstring».«implode_explode» «mlstring».«explode_11» «mlstring».«LENGTH_explode» «mlstring».«strlen_implode» «mlstring».«substring_full» «mlstring».«strcat_assoc» «mlstring».«strcat_nil» «mlstring».«mlstring_common_prefix» «mlstring».«mlstring_common_char_prefix» «mlstring».«mlstring_common_suffix» «mlstring».«explode_strcat» «mlstring».«strlen_strcat» «mlstring».«explode_toString» «mlstring».«strlen_toString» «mlstring».«substring_0» «mlstring».«ALL_DISTINCT_MAP_implode» «mlstring».«ALL_DISTINCT_MAP_explode» «mlstring».«concat_sing» «mlstring».«char_to_word8_def» «mlstring».«word8_to_char_def» «labSem».«is_Label_def» «labSem».«reg_imm_def» «labSem».«arith_upd_def» «labSem».«fp_upd_def» «labSem».«mem_op_def» «labSem».«asm_inst_def» «gen_gc_partial».«has_old_ptr_simp» «gen_gc_partial».«heap_length_to_gen_heap_list» «gen_gc_partial».«el_length_not_zero» «gen_gc_partial».«heap_restrict_NIL» «gen_gc_partial».«to_gen_heap_NIL» «gen_gc_partial».«to_gen_heap_list_NIL» «gen_gc_partial».«f_old_ptrs_finite» «gen_gc_partial».«f_old_ptrs_finite_open» «gen_gc_partial».«isSomeDataElement_to_gen_heap_list» «gen_gc_partial».«heap_length_to_gen_heap_element» «gen_gc_partial».«isSomeDataElement_heap_lookup_heap_expand» «gen_gc_partial».«el_length_to_gen_heap_element» «bvlSem».«do_cmp_def» «bvlSem».«bvl_do_app_Ref» «bvlSem».«bvl_do_app_Cons» «asm».«is_load_def» «evaluate».«list_result_def» «evaluateProps».«no_ptr_eq_def» «evaluateProps».«dest_IO_event_def» «evaluateProps».«io_events_mono_refl» «evaluateProps».«list_result_eq_Rval» «evaluateProps».«list_result_eq_Rerr» «evaluateProps».«result_rel_list_result» «evaluateProps».«evaluate_nil» «evaluateProps».«evaluate_decs_nil» «evaluateProps».«do_eval_NONE» «typeSound».«v_unchanged» «semanticPrimitives».«one_con_check_def» «semanticPrimitives».«dest_Litv_def» «semanticPrimitives».«the_Litv_IntLit_def» «semanticPrimitives».«the_Litv_Word8_def» «semanticPrimitives».«the_Litv_Word64_def» «semanticPrimitives».«the_Litv_Float64_def» «semanticPrimitives».«the_Litv_Char_def» «semanticPrimitives».«the_Boolv_def» «semanticPrimitives».«num_cmp_def» «semanticPrimitives».«int_cmp_def» «semanticPrimitives».«str_cmp_def» «misc».«append_thm» «misc».«SmartAppend_def» «misc».«append_SmartAppend» «misc».«MAP_FST_I_PAIR_MAP» «misc».«MAX_LIST_APPEND» «misc».«MAX_LIST_SNOC» «misc».«max3_def» «misc».«domain_nat_set_from_list» «misc».«find_index_ALL_DISTINCT_EL» «misc».«EVERY2_RC_same» «misc».«I_PERMUTES» «misc».«FUN_FMAP_FAPPLY_FEMPTY_FAPPLY» «misc».«LESS_1» «misc».«num_from_hex_string_num_to_hex_string» «misc».«MAPi_ID» «misc».«OPT_MMAP_SOME» «misc».«CHR_w2n_n2w_ORD_simp» «misc».«n2w_ORD_CHR_w2n_simp» «misc».«FIELDS_NEQ_NIL» «misc».«splitlines_nil» «misc».«splitlines_eq_nil» «misc».«plus_0_I» «misc».«OPTION_MAP_I» «misc».«is_subseq_refl» «misc».«is_subseq_nil» «misc».«EVEN_make_even» «misc».«v2w_32_F» «misc».«v2w_32_T» «misc».«fmap_update_def» «ast».«every_exp_def» «mllist».«sort_MEM» «mllist».«sort_LENGTH» «mllist».«sort_set» «word_simp».«all_names_def» «wordSem».«is_word_def» «wordSem».«get_word_def» «wordSem».«bad_fun_return_def» «wordSem».«cont_loop_def» «wordSem».«exit_loop_def» «data_to_word_memoryProof».«ref_ptr_annot_def» «data_to_word_memoryProof».«ThunkBlock_11» «data_to_word_memoryProof».«find_ref_def» «data_to_word_memoryProof».«data_up_to_APPEND» «data_to_word_memoryProof».«isDataElement_lemmas» «data_to_word_memoryProof».«LENGTH_write_bytes» «data_to_word_memoryProof».«small_num_small_int» «data_to_word_memoryProof».«small_int_w2n» «data_to_word_memoryProof».«v_same_type_def» «data_to_word_memoryProof».«v_depth_def» «data_to_word_memoryProof».«elements_list_def» «data_to_word_memoryProof».«bit_pattern_1100» «data_to_word_memoryProof».«LUPDATE_REPLICATE» «data_to_word_memoryProof».«BlockRep_heap_length» «data_to_word_memoryProof».«word_cond_add_def» «data_to_word_gcProof».«compiler_adjust_set» «data_to_word_gcProof».«ABS_w2n» «data_to_word_gcProof».«get_var_set_var» «data_to_word_gcProof».«set_var_set_var» «data_to_word_gcProof».«toAList_LN» «data_to_word_gcProof».«adjust_set_LN» «data_to_word_gcProof».«adjust_var_eq_numeral» «data_to_word_gcProof».«adjust_var_NEQ_0» «data_to_word_gcProof».«adjust_var_NEQ» «data_to_word_gcProof».«three_not_0» «data_to_word_gcProof».«shift_length_NOT_ZERO» «data_to_word_gcProof».«code_oracle_rel_NextFree» «data_to_word_gcProof».«adjust_var_NOT_0» «data_to_word_gcProof».«inc_clock_0» «data_to_word_gcProof».«inc_clock_inc_clock» «data_to_word_gcProof».«mk_loc_jmup_exc_inc_clock» «data_to_word_gcProof».«loc_ok_def» «data_to_word_gcProof».«get_vars_termdep» «data_to_word_gcProof».«join_env_locals_insert_odd» «data_to_word_gcProof».«join_env_locals_insert_dest_odd» «data_to_word_gcProof».«MustTerminate_limit_NOT_0» «data_to_word_gcProof».«memory_rel_Temp» «data_to_word_gcProof».«adjust_var_not_15» «dataSem».«do_cmp_def» «dataSem».«lim_safe_part_def» «dataSem».«lim_safe_def» «dataSem».«do_lim_safe» «dataSem».«install_sfs_def» «dataSem».«set_vars_clock» «data_to_word».«lookup_word_op_def» «dataProps».«OPTION_MAP2_ADD_SOME_0» «dataProps».«OPTION_MAP2_MAX_CANCEL» «dataProps».«OPTION_MAP2_NONE» «dataProps».«the_NONE» «dataProps».«initial_state_simp» «dataProps».«initial_state_with_simp» «dataProps».«lim_safe_eq» «dataProps».«do_stack_const» «dataProps».«Boolv_11» «dataProps».«s_peak_heap» «dataProps».«FUNPOW_dec_clock_code» «dataProps».«set_var_const» «dataProps».«set_vars_const» «dataProps».«set_vars_with_const» «dataProps».«call_env_const» «dataProps».«push_env_const» «dataProps».«with_same_clock» «dataProps».«dec_clock_const» «dataProps».«add_space_const» «dataProps».«get_code_labels_def» «wordProps».«state_const» «wordProps».«PAIR_MAP_EQ_PAIR» «wordProps».«OPTION_CASE_OPTION_MAP» «wordProps».«get_var_with_const» «wordProps».«get_vars_with_const» «wordProps».«set_var_const» «wordProps».«set_var_with_const» «wordProps».«unset_var_const» «wordProps».«unset_var_with_const» «wordProps».«set_vars_const» «wordProps».«set_vars_with_const» «wordProps».«get_store_with_const» «wordProps».«set_store_const» «wordProps».«set_store_with_const» «wordProps».«push_env_const» «wordProps».«push_env_with_const» «wordProps».«pop_env_with_const» «wordProps».«call_env_const» «wordProps».«call_env_with_const» «wordProps».«flush_state_const» «wordProps».«flush_state_with_const» «wordProps».«has_space_with_const» «wordProps».«gc_with_const» «wordProps».«alloc_with_const» «wordProps».«get_fp_var_with_const» «wordProps».«set_fp_var_const» «wordProps».«set_fp_var_with_const» «wordProps».«mem_load_with_const» «wordProps».«mem_store_with_const» «wordProps».«word_exp_with_const» «wordProps».«assign_with_const» «wordProps».«inst_with_const» «wordProps».«jump_exc_with_const» «wordProps».«get_var_imm_with_const» «wordProps».«dec_clock_const» «wordProps».«sh_mem_set_var_with_const» «wordProps».«sh_mem_load_with_const» «wordProps».«sh_mem_load_byte_with_const» «wordProps».«sh_mem_load16_with_const» «wordProps».«sh_mem_load32_with_const» «wordProps».«sh_mem_store_with_const» «wordProps».«sh_mem_store_byte_with_const» «wordProps».«sh_mem_store16_with_const» «wordProps».«sh_mem_store32_with_const» «wordProps».«share_inst_with_const» «wordProps».«cut_state_with_const» «wordProps».«get_var_set_store» «wordProps».«get_var_set_fp_var» «wordProps».«with_locals_same_clock» «wordProps».«epoch_append_not_nil» «wordProps».«epoch_append_SING» «wordProps».«epoch_append_LENGTH» «wordProps».«shift_seq_0» «wordProps».«with_same_compile_oracle» «wordProps».«drop_trace_NIL_epoch» «wordProps».«drop_trace_new_epoch» «wordProps».«ptr_eq_trace_not_nil» «wordProps».«ptr_eq_trace_LENGTH_NOT_0» «wordProps».«trace_agrees_NIL» «wordProps».«ptr_eq_trace_prefix_refl» «wordProps».«ptr_eq_trace_prefix_NIL» «wordProps».«ptr_eq_trace_prefix_NIL_epoch» «wordProps».«ptr_eq_epochs_LENGTH» «wordProps».«inc_clock_0» «wordProps».«inc_clock_inc_clock» «wordProps».«word_cmp_Word_Word» «backendProps».«SND_pure_co» «backendProps».«FST_pure_co» «backendProps».«option_le_def» «backendProps».«option_le_refl» «backendProps».«option_le_SOME_0» «wordLang».«cutsets_max_def» «word_bignumProof».«array_write_cancel» «word_bignumProof».«reg_write_cancel» «word_bignumProof».«clock_write_simp» «word_bignumProof».«dec_clock_write_simp» «word_bignumProof».«reg_write_simp» «word_bignumProof».«array_write_simp» «word_bignumProof».«delete_vars_simp» «word_bignumProof».«FLOOKUP_DOMSUB» «gc_shared».«heap_length_NIL» «gc_shared».«heap_split_0» «word_gcFunctions».«shift_length_has_fp_ops» «word_gcFunctions».«word_gc_fun_assum_has_fp_ops» «word_gcFunctions».«word_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_has_fp_ops» «word_gcFunctions».«word_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_list_has_fp_ops» «word_gcFunctions».«word_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_roots_has_fp_ops» «word_gcFunctions».«word_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_refs_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_ref_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_full_gc_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_full_has_fp_ops» «word_gcFunctions».«word_gen_gc_has_fp_ops» «word_gcFunctions».«glob_real_has_fp_ops» «word_gcFunctions».«word_gc_fun_has_fp_ops» «word_simpProof».«evaluate_drop_consts» «wordConvs».«labels_rel_refl» «wordConvs».«get_code_labels_def» «wordConvs».«good_handlers_def» «data_to_word_assign_commonProof».«IMP_LESS_MustTerminate_limit» «data_to_word_assign_commonProof».«TWO_LESS_MustTerminate_limit» «data_to_word_assign_commonProof».«opt_map_plus_zero_id» «data_to_word_assign_commonProof».«state_rel_ignore_safe_for_space» «data_to_word_assign_commonProof».«state_rel_peak_heap_length» «data_to_word_assign_commonProof».«OPTION_MAP2_NONE»
hol4_add_simps «sptree».«domain_def» «sptree».«map_def» «sptree».«size_def» «dropWhile_def» «mapPartial_def» «OPTION_GUARD_def» «OPTION_CHOICE_def» «OPT_MMAP_def» «MAP2_DEF» «SUM_ALL_def» «NULL_DEF» «EVERY_DEF» «EXISTS_DEF»
set_option hol4.v2 true
set_option hol4.v3 true
set_option hol4.v4 true
set_option Elab.async false  -- the commands keep notes about the proof they are in
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace data_to_word_assign_memProof
open HOL
open asm (Addr Imm Load8 Lower Mem NotLower Reg Store8 addr arch_bytes arch_shift arch_width arch_width_bits binop cmp inst memop reg_imm)
open ast (Lsl Lsr opb shift)
open backendProps (option_le)
open backend_common (metadata word_shift)
open bvlSem (ValueArray ref)
open closLang (BoundsCheckArray BoundsCheckBit BoundsCheckByte ConfigGC CopyByte CopyWord DerefBit DerefByte El FinaliseCons Length LengthByte MemOp MutCons Ref RefArray RefByte ScanByte StringCmp Update UpdateBit UpdateByte UpdateCons XorByte mem_op op)
open dataLang (op_requires_names)
open dataSem (arch_size consume_space cut_state_opt do_app do_app_aux do_lim_safe do_stack limits no_thunks_in_refs pop_env size_of_heap size_of_heap_args size_of_stack small_num space_consumed stack stack_consumed v with_fresh_ts)
open data_to_word (AllocVar AssignCmp ByteCopyAdd_code ByteCopyAdd_location ByteCopyAlign_code ByteCopyAlign_location ByteCopyLoop_code ByteCopyLoop_location ByteCopyNewInit_code ByteCopyNew_code ByteCopyNew_location ByteCopyShiftWords_code ByteCopySub_code ByteCopySub_location ByteCopyWords_code MakeBytes None RefByte_code RefByte_location ScanByte_bulk ScanByte_code ScanByte_step ScanByte_word_body ScanEq_code ScanEq_location ScanNeq_code ScanNeq_location SilentFFI SmallLsr StringCmpLoop_code StringCmpLoop_location WordCopyAdd_code WordCopyAdd_location WordCopyLoop_code WordCopyLoop_location WordCopySub_code WordCopySub_location WordCopy_code WriteLastBytes XorLoop_code XorLoop_location adjust_sets adjust_var assign byte_len config gc_kind list_Seq make_byte_header make_header real_bit_offset real_byte_offset real_offset small_int)
open data_to_word_assign_commonProof (byte_copy_flush is_env)
open data_to_word_gcProof (cut_locals state_rel)
open data_to_word_memoryProof (Smallnum byte_copy_memory_rel get_real_addr get_real_offset last_bytes memcopy memcopy6 memcopy_bwd memory_rel store_list word_copy_bwd word_copy_fwd word_copy_source word_of_byte word_str_cmp_loop word_xor_bytes)
open ffi (ffi_state)
open misc (good_dimindex the)
open semanticPrimitives (Rabort Rerr Rtype_error Rval abort copy_array error_result)
open sptree (domain fromAList insert list_insert lookup union)
open stackLang (CurrHeap HeapLength NextFree Temp store_name)
open wordLang (Assign Call Const If Inst Load Loop Op Return Shift Skip Store Var exp prog)
open wordSem (Break Error Loc MustTerminate_limit NotEnoughSpace Result Word buffer call_env cut_envs cut_state dec_clock env_to_list evaluate get_var mem_load_byte_aux mem_store_byte_aux push_env set_vars stack_frame stack_size word_exp word_loc)

/- HOL4: ∀count c copy_source copy_target s memory domain final_memory return_value ret_section ret_label.
    memcopy count copy_source copy_target memory domain = SOME final_memory ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ s.memory = memory ∧ s.mdomain = domain ∧
    (∃md. lookup WordCopyAdd_location s.code = SOME (5,WordCopyAdd_code c,md)) ∧ count ≤ s.clock ∧
    2 * count < dimword (:α) ∧ get_var 0 s = SOME (Loc ret_section ret_label) ∧
    get_var 2 s = SOME (Word (n2w (2 * count))) ∧ get_var 4 s = SOME (Word copy_source) ∧
    get_var 6 s = SOME (Word copy_target) ∧ get_var 8 s = SOME return_value ⇒
    ∃maximum.
      evaluate (WordCopyAdd_code c,s) =
      (SOME (Result (Loc ret_section ret_label) [return_value]),
       s with
       <|clock := s.clock − count; memory := final_memory; locals := LN; locals_size := SOME 0; stack_max := maximum|>) ∧
      option_le maximum
        (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopyAdd_location s.stack_size))) -/
theorem WordCopyAdd_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (count : Nat) (c : config) (copy_source : word α) (copy_target : word α) (s : wordSem.state α γ ffi) (memory : word α → word_loc α) (domain : word α → Prop) (final_memory : word α → word_loc α) (return_value : word_loc α) (ret_section : Nat) (ret_label : Nat) :
    memcopy count copy_source copy_target memory domain = some final_memory ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.state.memory s = memory ∧
            wordSem.state.mdomain s = domain ∧
              (∃ md, lookup WordCopyAdd_location (wordSem.state.code s) = some (5, WordCopyAdd_code c, md)) ∧
                count ≤ wordSem.state.clock s ∧
                  2 * count < dimword α ∧
                    get_var 0 s = some (Loc ret_section ret_label) ∧
                      get_var 2 s = some (Word (n2w (2 * count))) ∧
                        get_var 4 s = some (Word copy_source) ∧
                          get_var 6 s = some (Word copy_target) ∧ get_var 8 s = some return_value →
      ∃ maximum,
        evaluate (WordCopyAdd_code c, s) =
            (some (Result (Loc ret_section ret_label) [return_value]),
              { s with
                locals := LN, locals_size := some 0, stack_max := maximum, memory := final_memory,
                clock := wordSem.state.clock s - count }) ∧
          option_le maximum
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                (lookup WordCopyAdd_location (wordSem.state.stack_size s)))) := by
  replayed

/- HOL4: ∀count c copy_source copy_target s memory domain final_memory return_value ret_section ret_label.
    memcopy_bwd count copy_source copy_target memory domain = SOME final_memory ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ s.memory = memory ∧ s.mdomain = domain ∧
    (∃md. lookup WordCopySub_location s.code = SOME (5,WordCopySub_code c,md)) ∧ count ≤ s.clock ∧
    2 * count < dimword (:α) ∧ get_var 0 s = SOME (Loc ret_section ret_label) ∧
    get_var 2 s = SOME (Word (n2w (2 * count))) ∧ get_var 4 s = SOME (Word copy_source) ∧
    get_var 6 s = SOME (Word copy_target) ∧ get_var 8 s = SOME return_value ⇒
    ∃maximum.
      evaluate (WordCopySub_code c,s) =
      (SOME (Result (Loc ret_section ret_label) [return_value]),
       s with
       <|clock := s.clock − count; memory := final_memory; locals := LN; locals_size := SOME 0; stack_max := maximum|>) ∧
      option_le maximum
        (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopySub_location s.stack_size))) -/
theorem WordCopySub_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (count : Nat) (c : config) (copy_source : word α) (copy_target : word α) (s : wordSem.state α γ ffi) (memory : word α → word_loc α) (domain : word α → Prop) (final_memory : word α → word_loc α) (return_value : word_loc α) (ret_section : Nat) (ret_label : Nat) :
    memcopy_bwd count copy_source copy_target memory domain = some final_memory ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.state.memory s = memory ∧
            wordSem.state.mdomain s = domain ∧
              (∃ md, lookup WordCopySub_location (wordSem.state.code s) = some (5, WordCopySub_code c, md)) ∧
                count ≤ wordSem.state.clock s ∧
                  2 * count < dimword α ∧
                    get_var 0 s = some (Loc ret_section ret_label) ∧
                      get_var 2 s = some (Word (n2w (2 * count))) ∧
                        get_var 4 s = some (Word copy_source) ∧
                          get_var 6 s = some (Word copy_target) ∧ get_var 8 s = some return_value →
      ∃ maximum,
        evaluate (WordCopySub_code c, s) =
            (some (Result (Loc ret_section ret_label) [return_value]),
              { s with
                locals := LN, locals_size := some 0, stack_max := maximum, memory := final_memory,
                clock := wordSem.state.clock s - count }) ∧
          option_le maximum
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                (lookup WordCopySub_location (wordSem.state.stack_size s)))) := by
  replayed

/- HOL4: k < 6 ⇒ copy_loop_ticks k = k + 1 -/
theorem copy_loop_ticks_small (k : Nat) : k < 6 → copy_loop_ticks k = k + 1 := by
  hol4 ⟨⟩ (simp_ [Once copy_loop_ticks_def])

/- HOL4: 6 ≤ k ⇒ copy_loop_ticks k = 1 + copy_loop_ticks (k − 6) -/
theorem copy_loop_ticks_large (k : Nat) : 6 ≤ k → copy_loop_ticks k = 1 + copy_loop_ticks (k - 6) := by
  hol4 ⟨⟩ (simp_ [Once copy_loop_ticks_def])

/- HOL4: ∀count c copy_source copy_target s memory domain final_memory return_value ret_section ret_label.
    memcopy6 count copy_source copy_target memory domain = SOME final_memory ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ s.memory = memory ∧ s.mdomain = domain ∧
    (∃md. lookup WordCopyLoop_location s.code = SOME (5,WordCopyLoop_code c,md)) ∧
    (∃md. lookup WordCopyAdd_location s.code = SOME (5,WordCopyAdd_code c,md)) ∧ copy_loop_ticks count ≤ s.clock ∧
    2 * count < dimword (:α) ∧ get_var 0 s = SOME (Loc ret_section ret_label) ∧
    get_var 2 s = SOME (Word (n2w (2 * count))) ∧ get_var 4 s = SOME (Word copy_source) ∧
    get_var 6 s = SOME (Word copy_target) ∧ get_var 8 s = SOME return_value ⇒
    ∃maximum.
      evaluate (WordCopyLoop_code c,s) =
      (SOME (Result (Loc ret_section ret_label) [return_value]),
       s with
       <|clock := s.clock − copy_loop_ticks count; memory := final_memory; locals := LN; locals_size := SOME 0;
         stack_max := maximum|>) ∧
      option_le maximum
        (OPTION_MAP2 MAX s.stack_max
           (OPTION_MAP2 MAX (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopyLoop_location s.stack_size))
              (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopyAdd_location s.stack_size)))) -/
theorem WordCopyLoop_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (count : Nat) (c : config) (copy_source : word α) (copy_target : word α) (s : wordSem.state α γ ffi) (memory : word α → word_loc α) (domain : word α → Prop) (final_memory : word α → word_loc α) (return_value : word_loc α) (ret_section : Nat) (ret_label : Nat) :
    memcopy6 count copy_source copy_target memory domain = some final_memory ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.state.memory s = memory ∧
            wordSem.state.mdomain s = domain ∧
              (∃ md, lookup WordCopyLoop_location (wordSem.state.code s) = some (5, WordCopyLoop_code c, md)) ∧
                (∃ md, lookup WordCopyAdd_location (wordSem.state.code s) = some (5, WordCopyAdd_code c, md)) ∧
                  copy_loop_ticks count ≤ wordSem.state.clock s ∧
                    2 * count < dimword α ∧
                      get_var 0 s = some (Loc ret_section ret_label) ∧
                        get_var 2 s = some (Word (n2w (2 * count))) ∧
                          get_var 4 s = some (Word copy_source) ∧
                            get_var 6 s = some (Word copy_target) ∧ get_var 8 s = some return_value →
      ∃ maximum,
        evaluate (WordCopyLoop_code c, s) =
            (some (Result (Loc ret_section ret_label) [return_value]),
              { s with
                locals := LN, locals_size := some 0, stack_max := maximum, memory := final_memory,
                clock := wordSem.state.clock s - copy_loop_ticks count }) ∧
          option_le maximum
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 MAX
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                  (lookup WordCopyLoop_location (wordSem.state.stack_size s)))
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                  (lookup WordCopyAdd_location (wordSem.state.stack_size s))))) := by
  replayed

/- HOL4: arch_width_bits aw = dimindex (:α) ⇒ n2w (2 * k) ≪ (arch_shift aw − 1) = n2w k * bytes_in_word -/
theorem copy_byte_length {α : Type} [Nonempty α] (aw : arch_width) (k : Nat) :
    arch_width_bits aw = dimindex α →
      (word_lsl (n2w ((2 : Nat) * k)) (arch_shift aw - (1 : Nat)) : word α) = word_mul (n2w k) bytes_in_word := by
  hol4 ⟨⟩ (Cases_on aw
  \\ rw_ [asm.arch_width_bits_def, asm.arch_shift_def]
  \\ pop_assum (gsym assume_tac)
  \\ simp_ [bytes_in_word_def, word_mul_n2w, word_lsl_n2w])

/- HOL4: ∀count c copy_source copy_target s memory domain final_memory ticks return_value ret_section ret_label.
    word_copy_plan count copy_source copy_target memory domain = (ticks,SOME final_memory) ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ s.memory = memory ∧ s.mdomain = domain ∧
    (∃md. lookup WordCopyAdd_location s.code = SOME (5,WordCopyAdd_code c,md)) ∧
    (∃md. lookup WordCopySub_location s.code = SOME (5,WordCopySub_code c,md)) ∧
    (∃md. lookup WordCopyLoop_location s.code = SOME (5,WordCopyLoop_code c,md)) ∧ ticks ≤ s.clock ∧
    2 * count < dimword (:α) ∧ get_var 0 s = SOME (Loc ret_section ret_label) ∧
    get_var 2 s = SOME (Word (n2w (2 * count))) ∧ get_var 4 s = SOME (Word copy_source) ∧
    get_var 6 s = SOME (Word copy_target) ∧ get_var 8 s = SOME return_value ⇒
    ∃maximum.
      evaluate (WordCopy_code c,s) =
      (SOME (Result (Loc ret_section ret_label) [return_value]),
       s with
       <|clock := s.clock − ticks; memory := final_memory; locals := LN; locals_size := SOME 0; stack_max := maximum|>) ∧
      option_le maximum
        (OPTION_MAP2 MAX s.stack_max
           (OPTION_MAP2 MAX (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopySub_location s.stack_size))
              (OPTION_MAP2 MAX (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopyLoop_location s.stack_size))
                 (OPTION_MAP2 $+ (stack_size s.stack) (lookup WordCopyAdd_location s.stack_size))))) -/
theorem WordCopy_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (count : Nat) (c : config) (copy_source : word α) (copy_target : word α) (s : wordSem.state α γ ffi) (memory : word α → word_loc α) (domain : word α → Prop) (final_memory : word α → word_loc α) (ticks : Nat) (return_value : word_loc α) (ret_section : Nat) (ret_label : Nat) :
    word_copy_plan count copy_source copy_target memory domain = (ticks, some final_memory) ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.state.memory s = memory ∧
            wordSem.state.mdomain s = domain ∧
              (∃ md, lookup WordCopyAdd_location (wordSem.state.code s) = some (5, WordCopyAdd_code c, md)) ∧
                (∃ md, lookup WordCopySub_location (wordSem.state.code s) = some (5, WordCopySub_code c, md)) ∧
                  (∃ md, lookup WordCopyLoop_location (wordSem.state.code s) = some (5, WordCopyLoop_code c, md)) ∧
                    ticks ≤ wordSem.state.clock s ∧
                      2 * count < dimword α ∧
                        get_var 0 s = some (Loc ret_section ret_label) ∧
                          get_var 2 s = some (Word (n2w (2 * count))) ∧
                            get_var 4 s = some (Word copy_source) ∧
                              get_var 6 s = some (Word copy_target) ∧ get_var 8 s = some return_value →
      ∃ maximum,
        evaluate (WordCopy_code c, s) =
            (some (Result (Loc ret_section ret_label) [return_value]),
              { s with
                locals := LN, locals_size := some 0, stack_max := maximum, memory := final_memory,
                clock := wordSem.state.clock s - ticks }) ∧
          option_le maximum
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 MAX
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                  (lookup WordCopySub_location (wordSem.state.stack_size s)))
                (OPTION_MAP2 MAX
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                    (lookup WordCopyLoop_location (wordSem.state.stack_size s)))
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                    (lookup WordCopyAdd_location (wordSem.state.stack_size s)))))) := by
  replayed

/- HOL4: ∀copy_count copy_source copy_target copy_memory copy_domain.
    0 < dimindex (:α) DIV 8 ∧ 2 * (copy_count * (dimindex (:α) DIV 8)) < dimword (:α) ∧
    (∀i. i < copy_count ⇒
         copy_source + n2w i * bytes_in_word ∈ copy_domain ∧ copy_target + n2w i * bytes_in_word ∈ copy_domain) ⇒
    SND (word_copy_plan copy_count copy_source copy_target copy_memory copy_domain) =
    store_list copy_target (GENLIST (λi. copy_memory (copy_source + n2w i * bytes_in_word)) copy_count) copy_memory
      copy_domain -/
theorem word_copy_plan_store_list {α : Type} [Nonempty α] (copy_count : Nat) (copy_source : word α) (copy_target : word α) (copy_memory : word α → word_loc α) (copy_domain : word α → Prop) :
    (0 < dimindex α / 8 ∧
        2 * (copy_count * (dimindex α / 8)) < dimword α ∧
          ∀ (i : Nat),
            i < copy_count →
              IN (word_add copy_source (word_mul (n2w i) bytes_in_word)) copy_domain ∧
                IN (word_add copy_target (word_mul (n2w i) bytes_in_word)) copy_domain) →
      Prod.snd (word_copy_plan copy_count copy_source copy_target copy_memory copy_domain) =
        store_list copy_target
          (GENLIST (fun i => copy_memory (word_add copy_source (word_mul (n2w i) bytes_in_word))) copy_count) copy_memory
          copy_domain := by
  replayed

/- HOL4: ∀copy_count. copy_loop_ticks copy_count ≤ copy_count + 1 -/
theorem copy_loop_ticks_bound (copy_count : Nat) : copy_loop_ticks copy_count ≤ copy_count + 1 := by
  replayed

/- HOL4: ∀copy_count copy_source copy_target copy_memory copy_domain.
    FST (word_copy_plan copy_count copy_source copy_target copy_memory copy_domain) ≤ copy_count + 2 -/
theorem word_copy_plan_ticks_bound {α β : Type} [Nonempty α] [Nonempty β] (copy_count : Nat) (copy_source : word α) (copy_target : word α) (copy_memory : word α → β) (copy_domain : word α → Prop) :
    Prod.fst (word_copy_plan copy_count copy_source copy_target copy_memory copy_domain) ≤ copy_count + 2 := by
  hol4 ⟨copy_count copy_source copy_target copy_memory copy_domain⟩ ((qx_gen_tac copy_count \\ qx_gen_tac copy_source \\ qx_gen_tac copy_target \\ qx_gen_tac copy_memory \\ qx_gen_tac copy_domain)
  \\ rw_ [word_copy_plan_def]
  \\ with_thm copy_loop_ticks_bound (qspecl_then [copy_count] mp_tac)
  \\ decide_tac)
hol4_add_simps «data_to_word».«arch_size»
hol4_del_simps «NORMEQ_CONV»
hol4_del_simps «lift_disj_eq» «lift_imp_disj»
hol4_del_simps «DIV_NUMERAL_THM»
hol4_del_simps «fromAList_def» «domain_union» «domain_inter» «domain_difference» «domain_map» «sptree».«map_def» «sptree».«lookup_rwts» «sptree».«insert_notEmpty» «sptree».«isEmpty_union»

/- HOL4: ∀code_first code_rest t.
    evaluate (Seq code_first code_rest,t) = (λ(res,s1). if res = NONE then evaluate (code_rest,s1) else (res,s1)) (evaluate (code_first,t)) -/
theorem evaluate_Seq_step {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (code_first : prog) (code_rest : prog) (t : wordSem.state α γ ffi) :
    evaluate (wordLang.Seq code_first code_rest, t) =
      let (res, s1) := evaluate (code_first, t);
      if res = none then evaluate (code_rest, s1) else (res, s1) := by
  hol4 ⟨code_first code_rest t⟩ (rpt gen_tac
  \\ simp_ [Once wordSem.evaluate_def])

/- HOL4: good_dimindex (:α) ⇒ (w2w x = w2w y ⇔ x = y) -/
theorem w2w_byte_eq {α : Type} [Nonempty α] (x : word (Fin 8)) (y : word (Fin 8)) :
    good_dimindex α → ((w2w x : word α) = w2w y) = (x = y) := by
  replayed

/- HOL4: ∀w. w − 0x1010101w && ¬w && 0x80808080w ≠ 0w ⇔ ∃i. i < 4 ∧ w2w (w ⋙ (8 * i)) = 0w -/
theorem word_has_zero_byte_32 (w : word (Fin 32)) :
    (¬word_and (word_sub w (n2w 16843009)) (word_and (word_1comp w) (n2w 2155905152)) = n2w 0) =
      ∃ i, i < 4 ∧ (w2w (word_lsr w ((8 : Nat) * i)) : word (Fin 8)) = n2w 0 := by
  replayed

/- HOL4: ∀w. w − 0x101010101010101w && ¬w && 0x8080808080808080w ≠ 0w ⇔ ∃i. i < 8 ∧ w2w (w ⋙ (8 * i)) = 0w -/
theorem word_has_zero_byte_64 (w : word (Fin 64)) :
    (¬word_and (word_sub w (n2w 72340172838076673)) (word_and (word_1comp w) (n2w 9259542123273814144)) = n2w 0) =
      ∃ i, i < 8 ∧ (w2w (word_lsr w ((8 : Nat) * i)) : word (Fin 8)) = n2w 0 := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ (w − word_of_byte 1w && ¬w && word_of_byte 128w ≠ 0w ⇔ ∃i. i < dimindex (:α) DIV 8 ∧ w2w (w ⋙ (8 * i)) = 0w) -/
theorem word_has_zero_byte {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α →
      (¬word_and (word_sub w (word_of_byte (n2w 1))) (word_and (word_1comp w) (word_of_byte (n2w 128))) = n2w 0) =
        ∃ i, i < dimindex α / (8 : Nat) ∧ (w2w (word_lsr w ((8 : Nat) * i)) : word (Fin 8)) = n2w 0 := by
  replayed

/- HOL4: ∀a b be. good_dimindex (:α) ⇒ get_byte a (word_of_byte (w2w b)) be = b -/
theorem get_byte_word_of_byte {α : Type} [Nonempty α] (a : word α) (b : word (Fin 8)) (be : Prop) :
    good_dimindex α → get_byte a (word_of_byte (w2w b)) be = b := by
  replayed

/- HOL4: ∀w be. good_dimindex (:α) ⇒ (w − word_of_byte 1w && ¬w && word_of_byte 128w ≠ 0w ⇔ ∃i. i < dimindex (:α) DIV 8 ∧ get_byte (n2w i) w be = 0w) -/
theorem word_has_zero_get_byte {α : Type} [Nonempty α] (w : word α) (be : Prop) :
    good_dimindex α →
      (¬word_and (word_sub w (word_of_byte (n2w 1))) (word_and (word_1comp w) (word_of_byte (n2w 128))) = n2w 0) =
        ∃ i, i < dimindex α / 8 ∧ get_byte (n2w i) w be = n2w 0 := by
  replayed

/- HOL4: ∀a w v be. get_byte a (w ⊕ v) be = get_byte a w be ⊕ get_byte a v be -/
theorem get_byte_xor {α : Type} [Nonempty α] (a : word α) (w : word α) (v : word α) (be : Prop) :
    get_byte a (word_xor w v) be = word_xor (get_byte a w be) (get_byte a v be) := by
  hol4 ⟨a w v be⟩ (simp_ [get_byte_def, GSYM LSR_BITWISE, GSYM WORD_w2w_OVER_BITWISE])

/- HOL4: ∀w b be. good_dimindex (:α) ⇒ (w = word_of_byte (w2w b) ⇔ ∀i. i < dimindex (:α) DIV 8 ⇒ get_byte (n2w i) w be = b) -/
theorem word_eq_broadcast {α : Type} [Nonempty α] (w : word α) (b : word (Fin 8)) (be : Prop) :
    good_dimindex α → (w = word_of_byte (w2w b)) = ∀ (i : Nat), i < dimindex α / 8 → get_byte (n2w i) w be = b := by
  replayed

/- HOL4: ∀w needle neq be.
    good_dimindex (:α) ⇒
    (let
       v = w ⊕ word_of_byte (w2w needle)
     in
       (if neq then v ≠ 0w else v − word_of_byte 1w && ¬v && word_of_byte 128w ≠ 0w) ⇔ ∃i. i < dimindex (:α) DIV 8 ∧ (get_byte (n2w i) w be = needle ⇔ ¬neq)) -/
theorem ScanByte_word_test {α : Type} [Nonempty α] (w : word α) (needle : word (Fin 8)) (neq : Prop) (be : Prop) :
    good_dimindex α →
      let v := word_xor w (word_of_byte (w2w needle));
      (if neq then ¬v = n2w 0
        else ¬word_and (word_sub v (word_of_byte (n2w 1))) (word_and (word_1comp v) (word_of_byte (n2w 128))) = n2w 0) =
        ∃ i, i < dimindex α / 8 ∧ (get_byte (n2w i) w be = needle) = ¬neq := by
  hol4 ⟨w needle neq be⟩ (rpt gen_tac
  \\ strip_tac
  \\ Cases_on neq
  >- (simp_ [address.WORD_EQ_XOR_ZERO]
   \\ with_thm word_eq_broadcast (qspecl_then [w, needle, be] mp_tac)
   \\ simp_ [])
  \\ with_thm word_has_zero_get_byte (qspecl_then [w ^^^ word_of_byte (w2w needle), be] mp_tac)
  \\ simp_ [get_byte_xor, get_byte_word_of_byte, address.WORD_EQ_XOR_ZERO]
  \\ simp_ [EQ_SYM_EQ])

/- HOL4: ∀pointer i. good_dimindex (:α) ∧ byte_aligned pointer ∧ i < dimindex (:α) DIV 8 ⇒ byte_align (pointer + n2w i) = pointer -/
theorem ScanByte_aligned_offset {α : Type} [Nonempty α] (pointer : word α) (i : Nat) :
    good_dimindex α ∧ byte_aligned pointer ∧ i < dimindex α / 8 → byte_align (word_add pointer (n2w i)) = pointer := by
  replayed

/- HOL4: ∀m dm be pointer bs.
    good_dimindex (:α) ∧ byte_aligned pointer ∧ dimindex (:α) DIV 8 ≤ LENGTH bs ∧ (∀i. i < LENGTH bs ⇒ mem_load_byte_aux m dm be (pointer + n2w i) = SOME bs❲i❳) ⇒
    ∃w. m pointer = Word w ∧ pointer ∈ dm ∧ ∀i. i < dimindex (:α) DIV 8 ⇒ get_byte (n2w i) w be = bs❲i❳ -/
theorem ScanByte_load_word {α : Type} [Nonempty α] (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (pointer : word α) (bs : List (word (Fin 8))) :
    (good_dimindex α ∧
        byte_aligned pointer ∧
          dimindex α / 8 ≤ LENGTH bs ∧
            ∀ (i : Nat), i < LENGTH bs → mem_load_byte_aux m dm be (word_add pointer (n2w i)) = some (EL i bs)) →
      ∃ w, m pointer = Word w ∧ IN pointer dm ∧ ∀ (i : Nat), i < dimindex α / 8 → get_byte (n2w i) w be = EL i bs := by
  hol4 ⟨m dm be pointer bs⟩ (rpt gen_tac
  \\ strip_tac
  \\ hol_have (0 < LENGTH bs) by_ gvs [good_dimindex_def]
  \\ hol_have (mem_load_byte_aux m dm be pointer = some (EL 0 bs)) by_ (qpat_x_assum (∀ i, i < LENGTH bs → _) (qspecl_then [0] mp_tac)
   \\ simp_ [])
  \\ hol_have (byte_align pointer = pointer) by_ gvs [GSYM byte_align_aligned]
  \\ namedCases_on (m pointer) ["raw", "ret1 ret2"]
  \\ gvs [wordSem.mem_load_byte_aux_def]
  \\ qx_gen_tac i
  \\ strip_tac
  \\ hol_have (get_byte (pointer + n2w i) raw be = get_byte (n2w i) raw be) by_ (irule get_byte_eq
   \\ simp_ [ScanByte_aligned_offset])
  \\ qpat_x_assum (∀ i, i < LENGTH bs → _) (qspecl_then [i] mp_tac)
  \\ simp_ [ScanByte_aligned_offset])

/- HOL4: ∀c. arch_width_bits c.arch_width = dimindex (:α) ⇒
      arch_bytes c.arch_width = dimindex (:α) DIV 8 ∧ i2w (if arch_bytes c.arch_width = 4 then 16843009 else 72340172838076673) = word_of_byte 1w ∧
      i2w (128 * if arch_bytes c.arch_width = 4 then 16843009 else 72340172838076673) = word_of_byte 128w -/
theorem ScanByte_constants {α : Type} [Nonempty α] (c : config) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α / (8 : Nat) ∧
        (i2w
                (if arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) = 4 then int_of_num 16843009
                else int_of_num 72340172838076673) :
              word α) =
            word_of_byte (n2w 1) ∧
          (i2w
                (int_of_num 128 *
                  if arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) = 4 then int_of_num 16843009
                  else int_of_num 72340172838076673) :
              word α) =
            word_of_byte (n2w 128) := by
  replayed

/- HOL4: ∀t ret needle addr count index.
    get_vars [0; 2; 4; 6; 8] t = SOME [ret; needle; addr; count; index] ⇒
    cut_state (fromAList [(0,()); (2,()); (4,()); (6,()); (8,())],LN) t =
    SOME (t with locals := fromAList [(0,ret); (2,needle); (4,addr); (6,count); (8,index)]) -/
theorem cut_state_ScanByte {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (t : wordSem.state α γ ffi) (ret : word_loc α) (needle : word_loc α) (addr : word_loc α) (count : word_loc α) (index : word_loc α) :
    wordSem.get_vars [0, 2, 4, 6, 8] t = some [ret, needle, addr, count, index] →
      cut_state (fromAList [(0, ()), (2, ()), (4, ()), (6, ()), (8, ())], LN) t =
        some { t with locals := fromAList [(0, ret), (2, needle), (4, addr), (6, count), (8, index)] } := by
  replayed

/- HOL4: ∀t ret needle addr count index broadcast.
    get_vars [0; 2; 4; 6; 8; 10] t = SOME [ret; needle; addr; count; index; broadcast] ⇒
    cut_state (insert 10 () (fromAList [(0,()); (2,()); (4,()); (6,()); (8,())]),LN) t =
    SOME (t with locals := fromAList [(0,ret); (2,needle); (4,addr); (6,count); (8,index); (10,broadcast)]) -/
theorem cut_state_ScanByte_word {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (t : wordSem.state α γ ffi) (ret : word_loc α) (needle : word_loc α) (addr : word_loc α) (count : word_loc α) (index : word_loc α) (broadcast : word_loc α) :
    wordSem.get_vars [0, 2, 4, 6, 8, 10] t = some [ret, needle, addr, count, index, broadcast] →
      cut_state
          (sptree.insert 10 ()
              (fromAList [(0, ()), (2, ()), (4, ()), (6, ()), (8, ())]),
            LN)
          t =
        some { t with locals := fromAList [(0, ret), (2, needle), (4, addr), (6, count), (8, index), (10, broadcast)] } := by
  replayed

/- HOL4: ∀bs neq needle addr index t ret1 ret2.
    good_dimindex (:α) ∧ LENGTH bs < dimword (:α) ∧ LENGTH bs < t.clock ∧
    (∀i. i < LENGTH bs ⇒ mem_load_byte_aux t.memory t.mdomain t.be (addr + n2w i) = SOME bs❲i❳) ∧ get_var 0 t = SOME (Loc ret1 ret2) ∧
    get_var 2 t = SOME (Word (w2w needle)) ∧ get_var 4 t = SOME (Word addr) ∧ get_var 6 t = SOME (Word (n2w (LENGTH bs))) ∧ get_var 8 t = SOME (Word index) ⇒
    ∃ck.
      evaluate
        (Loop (fromAList [(0,()); (2,()); (4,()); (6,()); (8,())]) (If Equal 6 (Imm 0) (Return 0 [8]) (ScanByte_step neq))
           (fromAList [(0,()); (2,()); (4,()); (6,()); (8,())]),t) =
      (SOME (Result (Loc ret1 ret2) [Word (index + 2w * n2w (LENGTH (FST (SPLITP (λw. w = needle ⇔ ¬neq) bs))))]),
       t with <|clock := ck; locals := LN; locals_size := SOME 0|>) -/
theorem evaluate_ScanByte_tail {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (bs : List (word (Fin 8))) (neq : Prop) (needle : word (Fin 8)) (addr : word α) (index : word α) (t : wordSem.state α γ ffi) (ret1 : Nat) (ret2 : Nat) :
    good_dimindex α ∧
        LENGTH bs < dimword α ∧
          LENGTH bs < wordSem.state.clock t ∧
            (∀ (i : Nat),
                i < LENGTH bs →
                  mem_load_byte_aux (wordSem.state.memory t) (wordSem.state.mdomain t) (wordSem.state.be t)
                      (word_add addr (n2w i)) =
                    some (EL i bs)) ∧
              get_var 0 t = some (Loc ret1 ret2) ∧
                get_var 2 t = some (Word (w2w needle)) ∧
                  get_var 4 t = some (Word addr) ∧
                    get_var 6 t = some (Word (n2w (LENGTH bs))) ∧ get_var 8 t = some (Word index) →
      ∃ ck,
        evaluate
            (Loop (fromAList [(0, ()), (2, ()), (4, ()), (6, ()), (8, ())])
                (If asm.Equal 6 (Imm (int_of_num 0)) (Return 0 [8]) (ScanByte_step neq))
                (fromAList [(0, ()), (2, ()), (4, ()), (6, ()), (8, ())]),
              t) =
          (some
              (Result (Loc ret1 ret2)
                [Word
                    (word_add index
                      (word_mul (n2w 2) (n2w (LENGTH (Prod.fst (SPLITP (fun w => (w = needle) = ¬neq) bs))))))]),
            { t with locals := LN, locals_size := some 0, clock := ck }) := by
  replayed

/- HOL4: ∀c neq raw needle pointer index len t.
    good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ dimindex (:α) DIV 8 ≤ len ∧ len < dimword (:α) ∧ t.memory pointer = Word raw ∧
    pointer ∈ t.mdomain ∧ get_var 4 t = SOME (Word pointer) ∧ get_var 6 t = SOME (Word (n2w len)) ∧ get_var 8 t = SOME (Word index) ∧
    get_var 10 t = SOME (Word (word_of_byte (w2w needle))) ⇒
    (let
       v = raw ⊕ word_of_byte (w2w needle);
       u = if neq then set_var 1 (Word v) t else set_var 3 (Word (v − word_of_byte 1w && ¬v)) (set_var 1 (Word v) t)
     in
       evaluate (ScanByte_word_body c neq,t) =
       if ∃i. i < dimindex (:α) DIV 8 ∧ (get_byte (n2w i) raw t.be = needle ⇔ ¬neq) then (SOME (Break 0),u)
       else
         (NONE,
          set_var 8 (Word (index + 2w * n2w (dimindex (:α) DIV 8)))
            (set_var 6 (Word (n2w len − n2w (dimindex (:α) DIV 8))) (set_var 4 (Word (pointer + n2w (dimindex (:α) DIV 8))) u)))) -/
theorem evaluate_ScanByte_word_body {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (neq : Prop) (raw : word α) (needle : word (Fin 8)) (pointer : word α) (index : word α) (len : Nat) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          dimindex α / 8 ≤ len ∧
            len < dimword α ∧
              wordSem.state.memory t pointer = Word raw ∧
                IN pointer (wordSem.state.mdomain t) ∧
                  get_var 4 t = some (Word pointer) ∧
                    get_var 6 t = some (Word (n2w len)) ∧
                      get_var 8 t = some (Word index) ∧ get_var 10 t = some (Word (word_of_byte (w2w needle))) →
      let v := word_xor raw (word_of_byte (w2w needle));
      let u :=
        if neq then wordSem.set_var 1 (Word v) t
        else
          wordSem.set_var 3 (Word (word_and (word_sub v (word_of_byte (n2w 1))) (word_1comp v)))
            (wordSem.set_var 1 (Word v) t);
      evaluate (ScanByte_word_body c neq, t) =
        if ∃ i, i < dimindex α / 8 ∧ (get_byte (n2w i) raw (wordSem.state.be t) = needle) = ¬neq then (some (Break 0), u)
        else
          (none,
            wordSem.set_var 8 (Word (word_add index (word_mul (n2w 2) (n2w (dimindex α / 8)))))
              (wordSem.set_var 6 (Word (word_sub (n2w len) (n2w (dimindex α / 8))))
                (wordSem.set_var 4 (Word (word_add pointer (n2w (dimindex α / 8)))) u))) := by
  replayed

/- HOL4: ∀P k xs. k ≤ LENGTH xs ∧ (∀i. i < k ⇒ ¬P xs❲i❳) ⇒ LENGTH (FST (SPLITP P xs)) = k + LENGTH (FST (SPLITP P (DROP k xs))) -/
theorem SPLITP_skip_length {α : Type} [Nonempty α] (P : α → Prop) (k : Nat) (xs : List α) :
    (k ≤ LENGTH xs ∧ ∀ (i : Nat), i < k → ¬P (EL i xs)) →
      LENGTH (Prod.fst (SPLITP P xs)) = k + LENGTH (Prod.fst (SPLITP P (DROP k xs))) := by
  replayed

/- HOL4: ∀bs c neq needle addr index t ret1 ret2.
    good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ byte_aligned addr ∧ LENGTH bs < dimword (:α) ∧ LENGTH bs < t.clock ∧
    (∀i. i < LENGTH bs ⇒ mem_load_byte_aux t.memory t.mdomain t.be (addr + n2w i) = SOME bs❲i❳) ∧ get_var 0 t = SOME (Loc ret1 ret2) ∧
    get_var 2 t = SOME (Word (w2w needle)) ∧ get_var 4 t = SOME (Word addr) ∧ get_var 6 t = SOME (Word (n2w (LENGTH bs))) ∧ get_var 8 t = SOME (Word index) ∧
    get_var 10 t = SOME (Word (word_of_byte (w2w needle))) ⇒
    ∃ck.
      evaluate (ScanByte_bulk c neq,t) =
      (SOME (Result (Loc ret1 ret2) [Word (index + 2w * n2w (LENGTH (FST (SPLITP (λw. w = needle ⇔ ¬neq) bs))))]),
       t with <|clock := ck; locals := LN; locals_size := SOME 0|>) -/
theorem evaluate_ScanByte_bulk {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (bs : List (word (Fin 8))) (c : config) (neq : Prop) (needle : word (Fin 8)) (addr : word α) (index : word α) (t : wordSem.state α γ ffi) (ret1 : Nat) (ret2 : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          byte_aligned addr ∧
            LENGTH bs < dimword α ∧
              LENGTH bs < wordSem.state.clock t ∧
                (∀ (i : Nat),
                    i < LENGTH bs →
                      mem_load_byte_aux (wordSem.state.memory t) (wordSem.state.mdomain t) (wordSem.state.be t)
                          (word_add addr (n2w i)) =
                        some (EL i bs)) ∧
                  get_var 0 t = some (Loc ret1 ret2) ∧
                    get_var 2 t = some (Word (w2w needle)) ∧
                      get_var 4 t = some (Word addr) ∧
                        get_var 6 t = some (Word (n2w (LENGTH bs))) ∧
                          get_var 8 t = some (Word index) ∧ get_var 10 t = some (Word (word_of_byte (w2w needle))) →
      ∃ ck,
        evaluate (ScanByte_bulk c neq, t) =
          (some
              (Result (Loc ret1 ret2)
                [Word
                    (word_add index
                      (word_mul (n2w 2) (n2w (LENGTH (Prod.fst (SPLITP (fun w => (w = needle) = ¬neq) bs))))))]),
            { t with locals := LN, locals_size := some 0, clock := ck }) := by
  replayed

/- HOL4: ∀c pointer. arch_width_bits c.arch_width = dimindex (:α) ⇒ (pointer && i2w (&arch_bytes c.arch_width − 1) = 0w ⇔ byte_aligned pointer) -/
theorem ScanByte_alignment_test {α : Type} [Nonempty α] (c : config) (pointer : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (word_and pointer
            (i2w (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)) - int_of_num 1)) =
          n2w 0) =
        byte_aligned pointer := by
  replayed

/- HOL4: ∀c w.
    arch_width_bits c.arch_width = dimindex (:α) ⇒
    (let p = w ‖ w ≪ 8; q = p ‖ p ≪ 16 in (if arch_bytes c.arch_width = 4 then q else q ‖ q ≪ 32) = word_of_byte w) -/
theorem ScanByte_broadcast {α : Type} [Nonempty α] (c : config) (w : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      let p := word_or w (word_lsl w 8);
      let q := word_or p (word_lsl p 16);
      (if arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) = 4 then q else word_or q (word_lsl q 32)) =
        word_of_byte w := by
  hol4 ⟨c w⟩ (rpt gen_tac
  \\ Cases_on (c.arch_width)
  \\ simp_ [asm.arch_width_bits_def, asm.arch_bytes_def]
  \\ disch_then (gsym assume_tac)
  \\ simp_ [word_of_byte_def, WORD_OR_COMM])

/- HOL4: ∀c neq. (if neq then ScanNeq_code c else ScanEq_code c) = ScanByte_code c neq -/
theorem ScanByte_code_cases (c : config) (neq : Prop) :
    (if neq then ScanNeq_code c else ScanEq_code c) = ScanByte_code c neq := by
  hol4 ⟨c neq⟩ (rpt gen_tac
  \\ Cases_on neq
  \\ simp_ [ScanNeq_code_def, ScanEq_code_def])

/- HOL4: ∀neq head needle pointer remaining index t ret1 ret2.
    good_dimindex (:α) ∧ mem_load_byte_aux t.memory t.mdomain t.be pointer = SOME head ∧ get_var 0 t = SOME (Loc ret1 ret2) ∧
    get_var 2 t = SOME (Word (w2w needle)) ∧ get_var 4 t = SOME (Word pointer) ∧ get_var 6 t = SOME (Word remaining) ∧ get_var 8 t = SOME (Word index) ⇒
    evaluate (ScanByte_step neq,t) =
    if head = needle ⇔ ¬neq then (SOME (Result (Loc ret1 ret2) [Word index]),t with <|locals := LN; locals_size := SOME 0|>)
    else (NONE,set_var 8 (Word (index + 2w)) (set_var 6 (Word (remaining − 1w)) (set_var 4 (Word (pointer + 1w)) (set_var 1 (Word (w2w head)) t)))) -/
theorem evaluate_ScanByte_step {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (neq : Prop) (head : word (Fin 8)) (needle : word (Fin 8)) (pointer : word α) (remaining : word α) (index : word α) (t : wordSem.state α γ ffi) (ret1 : Nat) (ret2 : Nat) :
    good_dimindex α ∧
        mem_load_byte_aux (wordSem.state.memory t) (wordSem.state.mdomain t) (wordSem.state.be t) pointer = some head ∧
          get_var 0 t = some (Loc ret1 ret2) ∧
            get_var 2 t = some (Word (w2w needle)) ∧
              get_var 4 t = some (Word pointer) ∧ get_var 6 t = some (Word remaining) ∧ get_var 8 t = some (Word index) →
      evaluate (ScanByte_step neq, t) =
        if (head = needle) = ¬neq then
          (some (Result (Loc ret1 ret2) [Word index]), { t with locals := LN, locals_size := some 0 })
        else
          (none,
            wordSem.set_var 8 (Word (word_add index (n2w 2)))
              (wordSem.set_var 6 (Word (word_sub remaining (n2w 1)))
                (wordSem.set_var 4 (Word (word_add pointer (n2w 1))) (wordSem.set_var 1 (Word (w2w head)) t)))) := by
  replayed

/- HOL4: ∀c w t next.
    arch_width_bits c.arch_width = dimindex (:α) ∧ get_var 2 t = SOME (Word w) ⇒
    evaluate
      (list_Seq
         [Assign 10 (Op Or [Var 2; ShiftN Lsl (Var 2) 8]); Assign 10 (Op Or [Var 10; ShiftN Lsl (Var 10) 16]);
          if arch_bytes c.arch_width = 4 then Skip else Assign 10 (Op Or [Var 10; ShiftN Lsl (Var 10) 32]); next],t) =
    evaluate (next,set_var 10 (Word (word_of_byte w)) t) -/
theorem evaluate_ScanByte_broadcast {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (w : word α) (t : wordSem.state α γ ffi) (next : prog) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧ get_var 2 t = some (Word w) →
      evaluate
          (list_Seq
              [Assign 10 (Op asm.Or [Var 2, Shift Lsl (Var 2) (Const (int_of_num 8))]),
                Assign 10 (Op asm.Or [Var 10, Shift Lsl (Var 10) (Const (int_of_num 16))]),
                if arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) = 4 then Skip
                else Assign 10 (Op asm.Or [Var 10, Shift Lsl (Var 10) (Const (int_of_num 32))]),
                next],
            t) =
        evaluate (next, wordSem.set_var 10 (Word (word_of_byte w)) t) := by
  replayed

/- HOL4: ∀bs c neq needle addr index t ret1 ret2.
    good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ LENGTH bs < dimword (:α) ∧ LENGTH bs < t.clock ∧
    (∀i. i < LENGTH bs ⇒ mem_load_byte_aux t.memory t.mdomain t.be (addr + n2w i) = SOME bs❲i❳) ∧
    (∃md.
       lookup (if neq then ScanNeq_location else ScanEq_location) t.code =
       SOME (5,if neq then ScanNeq_code c else ScanEq_code c,md)) ∧ get_var 0 t = SOME (Loc ret1 ret2) ∧
    get_var 2 t = SOME (Word (w2w needle)) ∧ get_var 4 t = SOME (Word addr) ∧
    get_var 6 t = SOME (Word (n2w (LENGTH bs))) ∧ get_var 8 t = SOME (Word index) ⇒
    ∃ck max_stack.
      evaluate (if neq then ScanNeq_code c else ScanEq_code c,t) =
      (SOME (Result (Loc ret1 ret2) [Word (index + 2w * n2w (LENGTH (FST (SPLITP (λw. w = needle ⇔ ¬neq) bs))))]),
       t with <|clock := ck; stack_max := max_stack; locals := LN; locals_size := SOME 0|>) ∧
      (max_stack ≠ t.stack_max ⇒
       max_stack =
       OPTION_MAP2 MAX t.stack_max
         (OPTION_MAP2 $+ (stack_size t.stack) (lookup (if neq then ScanNeq_location else ScanEq_location) t.stack_size))) -/
theorem evaluate_ScanByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (bs : List (word (Fin 8))) (c : config) (neq : Prop) (needle : word (Fin 8)) (addr : word α) (index : word α) (t : wordSem.state α γ ffi) (ret1 : Nat) (ret2 : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          LENGTH bs < dimword α ∧
            LENGTH bs < wordSem.state.clock t ∧
              (∀ (i : Nat),
                  i < LENGTH bs →
                    mem_load_byte_aux (wordSem.state.memory t) (wordSem.state.mdomain t) (wordSem.state.be t)
                        (word_add addr (n2w i)) =
                      some (EL i bs)) ∧
                (∃ md,
                    lookup (if neq then ScanNeq_location else ScanEq_location) (wordSem.state.code t) =
                      some (5, if neq then ScanNeq_code c else ScanEq_code c, md)) ∧
                  get_var 0 t = some (Loc ret1 ret2) ∧
                    get_var 2 t = some (Word (w2w needle)) ∧
                      get_var 4 t = some (Word addr) ∧
                        get_var 6 t = some (Word (n2w (LENGTH bs))) ∧ get_var 8 t = some (Word index) →
      ∃ ck max_stack,
        evaluate (if neq then ScanNeq_code c else ScanEq_code c, t) =
            (some
                (Result (Loc ret1 ret2)
                  [Word
                      (word_add index
                        (word_mul (n2w 2) (n2w (LENGTH (Prod.fst (SPLITP (fun w => (w = needle) = ¬neq) bs))))))]),
              { t with locals := LN, locals_size := some 0, stack_max := max_stack, clock := ck }) ∧
          (¬max_stack = wordSem.state.stack_max t →
            max_stack =
              OPTION_MAP2 MAX (wordSem.state.stack_max t)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                  (lookup (if neq then ScanNeq_location else ScanEq_location) (wordSem.state.stack_size t)))) := by
  replayed

/- HOL4: ∀c s a b k.
    get_var 4 s = SOME (Word a) ∧ get_var 6 s = SOME (Word b) ∧ k = n2w (arch_bytes c.arch_width) ∧ a ∈ s.mdomain ∧
    a + k ∈ s.mdomain ∧ a + 2w * k ∈ s.mdomain ∧ b ∈ s.mdomain ∧ b + k ∈ s.mdomain ∧ b + 2w * k ∈ s.mdomain ⇒
    evaluate (ByteCopyWords_code c,s) =
    (NONE,
     set_var 5 (s.memory (a + 2w * k)) (set_var 3 (s.memory (a + k)) (set_var 1 (s.memory a) s)) with
     memory := s.memory⦇b + 2w * k ↦ s.memory (a + 2w * k); b + k ↦ s.memory (a + k); b ↦ s.memory a⦈) -/
theorem evaluate_ByteCopyWords {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (s : wordSem.state α β γ) (a : word α) (b : word α) (k : word α) :
    get_var 4 s = some (Word a) ∧
        get_var 6 s = some (Word b) ∧
          k = n2w (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)) ∧
            IN a (wordSem.state.mdomain s) ∧
              IN (word_add a k) (wordSem.state.mdomain s) ∧
                IN (word_add a (word_mul (n2w 2) k)) (wordSem.state.mdomain s) ∧
                  IN b (wordSem.state.mdomain s) ∧
                    IN (word_add b k) (wordSem.state.mdomain s) ∧
                      IN (word_add b (word_mul (n2w 2) k)) (wordSem.state.mdomain s) →
      evaluate (ByteCopyWords_code c, s) =
        (none,
          {
            wordSem.set_var 5 (wordSem.state.memory s (word_add a (word_mul (n2w 2) k)))
              (wordSem.set_var 3 (wordSem.state.memory s (word_add a k))
                (wordSem.set_var 1 (wordSem.state.memory s a) s)) with
            memory :=
              UPDATE (word_add b (word_mul (n2w 2) k)) (wordSem.state.memory s (word_add a (word_mul (n2w 2) k)))
                (UPDATE (word_add b k) (wordSem.state.memory s (word_add a k))
                  (UPDATE b (wordSem.state.memory s a) (wordSem.state.memory s))) }) := by
  replayed

/- HOL4: ∀c s a b carry sh back k w1 w2 w3.
    get_var 4 s = SOME (Word a) ∧ get_var 6 s = SOME (Word b) ∧ get_var 10 s = SOME (Word carry) ∧
    get_var 12 s = SOME (Word sh) ∧ get_var 14 s = SOME (Word back) ∧ w2n sh < dimindex (:α) ∧
    w2n back < dimindex (:α) ∧ k = n2w (arch_bytes c.arch_width) ∧ s.memory a = Word w1 ∧ s.memory (a + k) = Word w2 ∧
    s.memory (a + 2w * k) = Word w3 ∧ a ∈ s.mdomain ∧ a + k ∈ s.mdomain ∧ a + 2w * k ∈ s.mdomain ∧ b ∈ s.mdomain ∧
    b + k ∈ s.mdomain ∧ b + 2w * k ∈ s.mdomain ⇒
    (let
       push w = if c.be then w ⋙ w2n sh else w ≪ w2n sh;
       pull w = if c.be then w ≪ w2n back else w ⋙ w2n back;
       out1 = carry ‖ push w1;
       out2 = pull w1 ‖ push w2;
       out3 = pull w2 ‖ push w3
     in
       evaluate (ByteCopyShiftWords_code c,s) =
       (NONE,
        set_var 10 (Word (pull w3))
          (set_var 7 (Word out3) (set_var 5 (Word w3) (set_var 3 (Word w2) (set_var 1 (Word w1) s)))) with
        memory := s.memory⦇b + 2w * k ↦ Word out3; b + k ↦ Word out2; b ↦ Word out1⦈)) -/
theorem evaluate_ByteCopyShiftWords {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (s : wordSem.state α γ ffi) (a : word α) (b : word α) (carry : word α) (sh : word α) (back : word α) (k : word α) (w1 : word α) (w2 : word α) (w3 : word α) :
    get_var 4 s = some (Word a) ∧
        get_var 6 s = some (Word b) ∧
          get_var 10 s = some (Word carry) ∧
            get_var 12 s = some (Word sh) ∧
              get_var 14 s = some (Word back) ∧
                w2n sh < dimindex α ∧
                  w2n back < dimindex α ∧
                    k = n2w (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)) ∧
                      wordSem.state.memory s a = Word w1 ∧
                        wordSem.state.memory s (word_add a k) = Word w2 ∧
                          wordSem.state.memory s (word_add a (word_mul (n2w 2) k)) = Word w3 ∧
                            IN a (wordSem.state.mdomain s) ∧
                              IN (word_add a k) (wordSem.state.mdomain s) ∧
                                IN (word_add a (word_mul (n2w 2) k)) (wordSem.state.mdomain s) ∧
                                  IN b (wordSem.state.mdomain s) ∧
                                    IN (word_add b k) (wordSem.state.mdomain s) ∧
                                      IN (word_add b (word_mul (n2w 2) k)) (wordSem.state.mdomain s) →
      let push := fun w =>
        if data_to_word.recordtype.config.seldef.be c then word_lsr w (w2n sh) else word_lsl w (w2n sh);
      let pull := fun w =>
        if data_to_word.recordtype.config.seldef.be c then word_lsl w (w2n back) else word_lsr w (w2n back);
      let out1 := word_or carry (push w1);
      let out2 := word_or (pull w1) (push w2);
      let out3 := word_or (pull w2) (push w3);
      evaluate (ByteCopyShiftWords_code c, s) =
        (none,
          {
            wordSem.set_var 10 (Word (pull w3))
              (wordSem.set_var 7 (Word out3)
                (wordSem.set_var 5 (Word w3) (wordSem.set_var 3 (Word w2) (wordSem.set_var 1 (Word w1) s)))) with
            memory :=
              UPDATE (word_add b (word_mul (n2w 2) k)) (Word out3)
                (UPDATE (word_add b k) (Word out2) (UPDATE b (Word out1) (wordSem.state.memory s))) }) := by
  replayed

/- HOL4: byte_copy_flush be 0 carry b m = m -/
theorem byte_copy_flush_zero {α β : Type} [Nonempty α] [Nonempty β] (be : Prop) (carry : word β) (b : word α) (m : word α → word_loc β) :
    byte_copy_flush be 0 carry b m = m := by
  hol4 ⟨⟩ (simp_ [byte_copy_flush_def])

/- HOL4: ∀c d s b carry old.
    good_dimindex (:α) ∧ d < dimindex (:α) DIV 8 ∧ get_var 6 s = SOME (Word b) ∧ get_var 10 s = SOME (Word carry) ∧
    get_var 12 s = SOME (Word (n2w (8 * d))) ∧ (d ≠ 0 ⇒ b ∈ s.mdomain ∧ s.memory b = Word old) ⇒
    (let
       push = if c.be then Lsr else Lsl;
       out = carry ‖ old && if c.be then -1w ⋙ (8 * d) else -1w ≪ (8 * d)
     in
       evaluate
         (If Equal 12 (Imm 0) Skip
            (list_Seq
               [Assign 1 (Op Or [Var 10; Op And [Load (Var 6); Shift push (Const (-1)) (Var 12)]]); Store (Var 6) 1;
                Assign 6 (Op Add [Var 6; ShiftN Lsr (Var 12) 3])]),s) =
       (NONE,
        if d = 0 then s
        else set_var 6 (Word (b + n2w d)) (set_var 1 (Word out) (s with memory := s.memory⦇b ↦ Word out⦈)))) -/
theorem evaluate_ByteCopyFlush {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (d : Nat) (s : wordSem.state α γ ffi) (b : word α) (carry : word α) (old : word α) :
    good_dimindex α ∧
        d < dimindex α / 8 ∧
          get_var 6 s = some (Word b) ∧
            get_var 10 s = some (Word carry) ∧
              get_var 12 s = some (Word (n2w (8 * d))) ∧
                (¬d = 0 → IN b (wordSem.state.mdomain s) ∧ wordSem.state.memory s b = Word old) →
      let push := if data_to_word.recordtype.config.seldef.be c then Lsr else Lsl;
      let out :=
        word_or carry
          (word_and old
            (if data_to_word.recordtype.config.seldef.be c then word_lsr (word_2comp (n2w 1)) (8 * d)
            else word_lsl (word_2comp (n2w 1)) (8 * d)));
      evaluate
          (If asm.Equal 12 (Imm (int_of_num 0)) Skip
              (list_Seq
                [Assign 1 (Op asm.Or [Var 10, Op asm.And [Load (Var 6), Shift push (Const (-int_of_num 1)) (Var 12)]]),
                  Store (Var 6) 1, Assign 6 (Op asm.Add [Var 6, Shift Lsr (Var 12) (Const (int_of_num 3))])]),
            s) =
        (none,
          if d = 0 then s
          else
            wordSem.set_var 6 (Word (word_add b (n2w d)))
              (wordSem.set_var 1 (Word out) { s with memory := UPDATE b (Word out) (wordSem.state.memory s) })) := by
  replayed
hol4_add_simps «integer_word».«i2w_pos» «integer_word».«i2w_w2i» «i2w_neg» «i2w_sub1» «data_to_word_memoryProof».«compiler_all_ones_i2w» «data_to_word».«get_lowerbits_def» «data_to_word».«make_ptr_def» «data_to_word».«make_cons_ptr_def»

/- HOL4: get_var v t = SOME (Word i_w) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
  get_real_offset i_w = SOME y ⇒
  word_exp t (real_offset c v) = SOME (Word y) -/
theorem get_real_offset_lemma {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (v : Nat) (t : wordSem.state α β γ) (i_w : word α) (c : config) (y : word α) :
    get_var v t = some (Word i_w) ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            get_real_offset i_w = some y →
      word_exp t (real_offset c v) = some (Word y) := by
  hol4 ⟨⟩ (fs [get_real_offset_def, backend_common.word_shift_def, data_to_word.arch_size]
  \\ every_case_tac
  \\ fs []
  \\ fs [wordSem.get_var_def, real_offset_def, backend_common.word_shift_def, data_to_word.arch_size]
  \\ (fs [wordSem.evaluate_def, wordSem.word_exp_def, wordSem.set_var_def, set_var_def, wordSem.get_store_def, wordSem.get_var_def, wordSem.the_words_def, wordSem.mem_load_def, wordSem.word_op_def, wordSem.word_sh_def])
  \\ fs []
  \\ fs [good_dimindex_def, dimword_def, bytes_in_word_def]
  \\ rw_ []
  \\ fs [wordSem.get_var_def, real_offset_def, backend_common.word_shift_def, data_to_word.arch_size])

/- HOL4: get_var v t = SOME (Word w) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  word_exp t (real_byte_offset c v) = SOME (Word (w ⋙ 1)) -/
theorem get_real_byte_offset_lemma {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (v : Nat) (t : wordSem.state α β γ) (w : word α) (c : config) :
    get_var v t = some (Word w) ∧
        good_dimindex α ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      word_exp t (real_byte_offset c v) = some (Word (word_lsr w 1)) := by
  replayed

/- HOL4: memory_rel c be ts x.refs x.space t.store t.memory t.mdomain (x1::x2::x3::xs) ⇒
  memory_rel c be ts x.refs x.space t.store t.memory t.mdomain (x3::x1::x2::xs) -/
theorem reorder_lemma {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (c : config) (be : Prop) (ts : Nat) (x : dataSem.state β γ) (t : wordSem.state α δ ε) (x1 : v × word_loc α) (x2 : v × word_loc α) (x3 : v × word_loc α) (xs : List (v × word_loc α)) :
    memory_rel c be ts (dataSem.state.refs x) (dataSem.state.space x) (wordSem.state.store t) (wordSem.state.memory t)
        (wordSem.state.mdomain t) (x1 :: x2 :: x3 :: xs) →
      memory_rel c be ts (dataSem.state.refs x) (dataSem.state.space x) (wordSem.state.store t) (wordSem.state.memory t)
        (wordSem.state.mdomain t) (x3 :: x1 :: x2 :: xs) := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs []
  \\ rw_ []
  \\ fs [])

/- HOL4: env_to_list y2 permute = (l',permute') ∧ cut_envs (adjust_sets keep_names) locals = SOME (y1,y2) ∧
  lookup 0 (union y2 y1) = SOME (Loc l1 l2) ⇒
  ALOOKUP l' 0 = NONE ∧ lookup 0 y1 = SOME (Loc l1 l2) -/
theorem lookup_loc_lemma {α : Type} [Nonempty α] (y2 : spt (word_loc α)) (permute : Nat → Nat → Nat) (l' : List (Nat × word_loc α)) (permute' : Nat → Nat → Nat) (keep_names : spt Unit) (locals : spt (word_loc α)) (y1 : spt (word_loc α)) (l1 : Nat) (l2 : Nat) :
    env_to_list y2 permute = (l', permute') ∧
        cut_envs (adjust_sets keep_names) locals = some (y1, y2) ∧ lookup 0 (union y2 y1) = some (Loc l1 l2) →
      ALOOKUP l' 0 = none ∧ lookup 0 y1 = some (Loc l1 l2) := by
  hol4 ⟨⟩ (strip_tac
  \\ imp_res_tac wordProps.env_to_list_lookup_equiv
  \\ gvs []
  \\ reverse conj_asm1_tac
  >- gvs [lookup_union]
  \\ gvs [adjust_sets_def, wordSem.cut_envs_def]
  \\ gvs [AllCaseEqs, wordSem.cut_names_def]
  \\ gvs [lookup_inter_alt, data_to_word_gcProof.NOT_0_domain])

/- HOL4: a * p + (b * p + k) = (a + b) * p + k -/
theorem header_sum_reassoc (a : Nat) (p : Nat) (b : Nat) (k : Nat) : a * p + (b * p + k) = (a + b) * p + k := by
  hol4 ⟨⟩ (rewrite_tac [RIGHT_ADD_DISTRIB, ADD_ASSOC])
hol4_add_simps «arch_bytes_word»

/- HOL4: set_vars [n] [w] t = set_var n w t -/
theorem set_vars_sing {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (w : word_loc α) (t : wordSem.state α β γ) :
    set_vars [n] [w] t = wordSem.set_var n w t := by
  hol4 ⟨⟩ (EVAL_TAC)

/- HOL4: n2w (2 * i) ≪ k = n2w i ≪ (k + 1) -/
theorem TWO_MUL_LSL {α : Type} [Nonempty α] (i : Nat) (k : Nat) :
    (word_lsl (n2w ((2 : Nat) * i)) k : word α) = word_lsl (n2w i) (k + (1 : Nat)) := by
  replayed

/- HOL4: n < dimindex (:α) ⇒
  word_exp s (SmallLsr e n) =
  case word_exp s e of
    NONE => if n = 0 then NONE else NONE
  | SOME (Word w) => SOME (Word (w ⋙ n))
  | SOME (Loc v6 v7) => if n = 0 then SOME (Loc v6 v7) else NONE -/
theorem word_exp_SmallLsr {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (s : wordSem.state α β γ) (e : exp) :
    n < dimindex α →
      word_exp s (SmallLsr e n) =
        match word_exp s e with
        | none => if n = 0 then none else none
        | some v1 =>
          match v1 with
          | .Word w => some (Word (word_lsr w n))
          | .Loc v6 v7 => if n = 0 then some (Loc v6 v7) else none := by
  replayed_by_kernel

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ good_dimindex (:α) ⇒
  evaluate (MakeBytes c n,s) =
  case get_var n s of
    NONE => (SOME Error,s)
  | SOME (Word w) => (NONE,set_var n (Word (word_of_byte (w ⋙ 1))) s)
  | SOME (Loc v6 v7) => (SOME Error,s) -/
theorem evaluate_MakeBytes {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (n : Nat) (s : wordSem.state α β γ) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧ good_dimindex α →
      evaluate (MakeBytes c n, s) =
        match get_var n s with
        | none => (some Error, s)
        | some v1 =>
          match v1 with
          | .Word w => (none, wordSem.set_var n (Word (word_of_byte (word_lsr w 1))) s)
          | .Loc _ _ => (some Error, s) := by
  replayed_by_kernel

/- HOL4: good_dimindex (:α) ⇒ w2w w ≪ 1 ⋙ 1 = w2w w -/
theorem w2w_shift_shift {α : Type} [Nonempty α] (w : word (Fin 8)) :
    good_dimindex α → (word_lsr (word_lsl (w2w w) 1) 1 : word α) = w2w w := by
  replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ good_dimindex (:α) ∧ w2n n < dimindex (:α) DIV 8 ∧
  get_vars [av; bv; nv] s = SOME [Word a; Word b; Word n] ∧ byte_aligned a ∧ a ∈ s.mdomain ∧ s.memory a = Word w ⇒
  evaluate (WriteLastBytes c av bv nv,s) =
  (NONE,s with memory := s.memory⦇a ↦ Word (last_bytes (w2n n) (w2w b) 0w w s.be)⦈) -/
theorem evaluate_WriteLastBytes {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (n : word α) (av : Nat) (bv : Nat) (nv : Nat) (s : wordSem.state α γ ffi) (a : word α) (b : word α) (w : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        good_dimindex α ∧
          w2n n < dimindex α / 8 ∧
            wordSem.get_vars [av, bv, nv] s = some [Word a, Word b, Word n] ∧
              byte_aligned a ∧ IN a (wordSem.state.mdomain s) ∧ wordSem.state.memory s a = Word w →
      evaluate (WriteLastBytes c av bv nv, s) =
        (none,
          { s with
            memory :=
              UPDATE a (Word (last_bytes (w2n n) (w2w b) (n2w 0) w (wordSem.state.be s))) (wordSem.state.memory s) }) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ byte_aligned (w * bytes_in_word) ∧ byte_aligned (bytes_in_word * w) -/
theorem byte_aligned_bytes_in_word {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → byte_aligned (word_mul w bytes_in_word) ∧ byte_aligned (word_mul bytes_in_word w) := by
  replayed

/- HOL4: (i + 4) DIV 4 = i DIV 4 + 1 -/
theorem ADD4DIV4 (i : Nat) : (i + 4) / 4 = i / 4 + 1 := by
  replayed

/- HOL4: (i + 8) DIV 8 = i DIV 8 + 1 -/
theorem ADD8DIV8 (i : Nat) : (i + 8) / 8 = i / 8 + 1 := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars [0; 1; 2] s.locals = SOME (vals ++ [Number (&if fl then 0 else 8)]) ∧
  t.clock = MustTerminate_limit (:α) − 1 ∧ pop_env s = SOME s1 ∧ is_env (HD s.stack) ∧
  s.locals_size = lookup RefByte_location s.stack_frame_sizes ∧ do_app (MemOp (RefByte fl)) vals s1 = Rval (v,s2) ⇒
  ∃q r new_c.
    evaluate (RefByte_code c,t) = (q,r) ∧
    if q = SOME NotEnoughSpace then
      r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
      (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
       case vals of
         [] => ARB
       | Number i::v1 =>
         i < 0 ∨ ¬small_num s.limits.arch_64_bit i ∨
         ¬(Num i DIV (arch_size s.limits DIV 8) < dimword (:α) DIV arch_size s.limits) ∨
         ¬(Num i DIV (arch_size s.limits DIV 8) + 1 < 2 ** c.len_size) ∨
         s1.limits.heap_limit < size_of_heap s1 + Num i DIV (arch_size s.limits DIV 8) + 2
       | Word64 v3::v1 => ARB
       | Block v5 v6 v7::v1 => ARB
       | CodePtr v11::v1 => ARB
       | RefPtr v13 v14::v1 => ARB)
    else
      ∃rv.
        q = SOME (Result (Loc l1 l2) [rv]) ∧
        state_rel c r1 r2 (s2 with <|locals := LN; locals_size := SOME 0; clock := new_c; stack := s.stack|>) r
          (SOME [(v,rv)]) locs -/
theorem RefByte_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (vals : List v) (fl : Prop) (s1 : dataSem.state γ ffi) (v : dataSem.v) (s2 : dataSem.state γ ffi) (r1 : Nat) (r2 : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars [0, 1, 2] (dataSem.state.locals s) =
            some (APPEND vals [dataSem.v.Number (int_of_num (if fl then 0 else 8))]) ∧
          wordSem.state.clock t = MustTerminate_limit α - 1 ∧
            pop_env s = some s1 ∧
              is_env (HD (dataSem.state.stack s)) ∧
                dataSem.state.locals_size s = lookup RefByte_location (dataSem.state.stack_frame_sizes s) ∧
                  do_app (MemOp (RefByte fl)) vals s1 = Rval (v, s2) →
      ∃ q r new_c,
        evaluate (RefByte_code c, t) = (q, r) ∧
          if q = some NotEnoughSpace then
            wordSem.state.ffi r = wordSem.state.ffi t ∧
              option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                  match vals with
                  | [] => ARB
                  | v :: _ =>
                    match v with
                    | .Number i =>
                      i < int_of_num 0 ∨
                        ¬small_num (limits.arch_64_bit (dataSem.state.limits s)) i ∨
                          ¬Num i / (arch_size (dataSem.state.limits s) / 8) <
                                dimword α / arch_size (dataSem.state.limits s) ∨
                            ¬Num i / (arch_size (dataSem.state.limits s) / 8) + 1 <
                                  2 ^ data_to_word.recordtype.config.seldef.len_size c ∨
                              limits.heap_limit (dataSem.state.limits s1) <
                                size_of_heap s1 + Num i / (arch_size (dataSem.state.limits s) / 8) + 2
                    | _ => ARB)
          else
            ∃ rv,
              q = some (Result (Loc l1 l2) [rv]) ∧
                state_rel c r1 r2
                  { s2 with locals := LN, locals_size := some 0, stack := dataSem.state.stack s, clock := new_c } r
                  (some [(v, rv)]) locs := by
  replayed_by_kernel

/- HOL4: cut_env ns s_locals = SOME env ⇒ cut_env ns env = SOME env -/
theorem cut_env_idempotent {α : Type} [Nonempty α] (ns : spt Unit) (s_locals : spt α) (env : spt α) :
    dataSem.cut_env ns s_locals = some env → dataSem.cut_env ns env = some env := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒
  ∃nf cu hl.
    FLOOKUP t.store NextFree = SOME (Word nf) ∧ FLOOKUP t.store CurrHeap = SOME (Word cu) ∧
    FLOOKUP t.store HeapLength = SOME (Word hl) -/
theorem state_rel_FLOOKUP_heap {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t none locs →
      ∃ nf cu hl,
        FLOOKUP (wordSem.state.store t) NextFree = some (Word nf) ∧
          FLOOKUP (wordSem.state.store t) CurrHeap = some (Word cu) ∧
            FLOOKUP (wordSem.state.store t) HeapLength = some (Word hl) := by
  hol4 ⟨⟩ (rw_ [state_rel_thm, data_to_word_memoryProof.memory_rel_def, data_to_word_memoryProof.heap_in_memory_store_def]
  \\ metis_tac [])

/- HOL4: c.call_empty_ffi ∧ state_rel c l1 l2 s t NONE locs ∧ cut_env (adjust_sets ns) t.locals = SOME env ⇒
  evaluate (SilentFFI c 3 (adjust_sets ns),t) =
  (NONE,t with <|locals := env; fp_regs := FEMPTY; memory := t.memory; ffi := t.ffi|>) -/
theorem evaluate_SilentFFI_3 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (ns : spt Unit) (env : spt (word_loc γ)) :
    data_to_word.recordtype.config.seldef.call_empty_ffi c ∧
        state_rel c l1 l2 s t none locs ∧ wordSem.cut_env (adjust_sets ns) (wordSem.state.locals t) = some env →
      evaluate (SilentFFI c 3 (adjust_sets ns), t) =
        (none, { t with locals := env, fp_regs := FEMPTY, memory := wordSem.state.memory t, ffi := wordSem.state.ffi t }) := by
  replayed
hol4_add_simps «i2w_int_or» «i2w_mod_pow2» «compiler_ptr_bits_i2w»

/- HOL4: (∃t k. op = MemOp (MutCons t k)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_MutCons {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ t k, op = MemOp (MutCons t k)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp UpdateCons ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_UpdateCons {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp UpdateCons →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp FinaliseCons ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FinaliseCons {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp FinaliseCons →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (LENGTH xs = 5 ⇔ ∃a1 a2 a3 a4 a5. xs = [a1; a2; a3; a4; a5]) ∧
  (5 = LENGTH xs ⇔ ∃a1 a2 a3 a4 a5. xs = [a1; a2; a3; a4; a5]) -/
theorem LENGTH_EQ_5 {α : Type} [Nonempty α] (xs : List α) :
    ((LENGTH xs = 5) = ∃ a1 a2 a3 a4 a5, xs = [a1, a2, a3, a4, a5]) ∧
      (5 = LENGTH xs) = ∃ a1 a2 a3 a4 a5, xs = [a1, a2, a3, a4, a5] := by
  replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ n < dimword (:α) DIV 8 ∧ good_dimindex (:α) ∧ MEM (Number (&n),a) vars ⇒
  ∃w. a = Word w ∧ w ⋙ 1 = n2w n -/
theorem memory_rel_get_num {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (n : Nat) (a : word_loc α) :
    memory_rel c be ts refs sp st m dm vars ∧
        n < dimword α / 8 ∧ good_dimindex α ∧ MEM (v.Number (int_of_num n), a) vars →
      ∃ w, a = Word w ∧ word_lsr w 1 = n2w n := by
  replayed

/- HOL4: get_var r s = SOME (Word w) ⇒
  word_exp s (Op Add [Var r; FALSE_CONST]) = SOME (Word (w + 0w)) ∧
  word_exp s (Op Add [Var r; Const 1]) = SOME (Word (w + 1w)) ∧
  word_exp s (Op Add [Var r; TRUE_CONST]) = SOME (Word (w + 2w)) ∧
  word_exp s (Op Add [Var r; Const 3]) = SOME (Word (w + 3w)) -/
theorem get_var_to_word_exp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (r : Nat) (s : wordSem.state α β γ) (w : word α) :
    get_var r s = some (Word w) →
      word_exp s (Op asm.Add [Var r, Const (int_of_num 0)]) = some (Word (word_add w (n2w 0))) ∧
        word_exp s (Op asm.Add [Var r, Const (int_of_num 1)]) = some (Word (word_add w (n2w 1))) ∧
          word_exp s (Op asm.Add [Var r, Const (int_of_num 2)]) = some (Word (word_add w (n2w 2))) ∧
            word_exp s (Op asm.Add [Var r, Const (int_of_num 3)]) = some (Word (word_add w (n2w 3))) := by
  hol4 ⟨⟩ (EVAL_TAC
  \\ rw_ [])

/- HOL4: word_exp s (Op Add [Var n; Const c]) = (case get_var n s of NONE => NONE | SOME (Word w) => SOME (Word (w + i2w c)) | SOME (Loc v6 v7) => NONE) ∧
  word_exp s (Op Sub [Var n; Const c]) = case get_var n s of NONE => NONE | SOME (Word w) => SOME (Word (w − i2w c)) | SOME (Loc v6 v7) => NONE -/
theorem word_exp_set {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (s : wordSem.state α β γ) (n : Nat) (c : Int) :
    (word_exp s (Op asm.Add [Var n, Const c]) =
        match get_var n s with
        | none => none
        | some v1 =>
          match v1 with
          | .Word w => some (Word (word_add w (i2w c)))
          | .Loc _ _ => none) ∧
      word_exp s (Op asm.Sub [Var n, Const c]) =
        match get_var n s with
        | none => none
        | some v1 =>
          match v1 with
          | .Word w => some (Word (word_sub w (i2w c)))
          | .Loc _ _ => none := by
  replayed_by_kernel

/- HOL4: good_dimindex (:α) ⇒ w2w (w2w w) = w -/
theorem good_dimindex_w2w_byte {α : Type} [Nonempty α] (w : word (Fin 8)) :
    good_dimindex α → w2w (w2w w : word α) = w := by
  hol4 ⟨⟩ (rw_ [good_dimindex_def]
  \\ simp_ [w2w_w2w]
  \\ match_mp_tac WORD_ALL_BITS
  \\ fs [])

/- HOL4: (set_var r v s).memory = s.memory ∧ (set_var r v s).mdomain = s.mdomain ∧ ((set_var r v s).be ⇔ s.be) ∧ (set_var r v s).code = s.code -/
theorem set_var_consts {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (r : Nat) (v : word_loc α) (s : wordSem.state α β γ) :
    wordSem.state.memory (wordSem.set_var r v s) = wordSem.state.memory s ∧
      wordSem.state.mdomain (wordSem.set_var r v s) = wordSem.state.mdomain s ∧
        wordSem.state.be (wordSem.set_var r v s) = wordSem.state.be s ∧
          wordSem.state.code (wordSem.set_var r v s) = wordSem.state.code s := by
  hol4 ⟨⟩ (fs [wordSem.set_var_def])

/- HOL4: get_var r (s with memory := m) = get_var r s -/
theorem get_var_consts {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (r : Nat) (m : word α → word_loc α) (s : wordSem.state α β γ) :
    get_var r { s with memory := m } = get_var r s := by
  hol4 ⟨⟩ (EVAL_TAC
  \\ rw_ [])

/- HOL4: ∀be n a1 a2 m dm ret_val l1 l2 s m1.
    word_copy_fwd be n a1 a2 m dm = SOME m1 ∧ s.memory = m ∧ s.mdomain = dm ∧ (s.be ⇔ be) ∧ good_dimindex (:α) ∧
    (∃md. lookup ByteCopyAdd_location s.code = SOME (5,ByteCopyAdd_code,md)) ∧ w2n n DIV 4 ≤ s.clock ∧
    get_var 0 s = SOME (Loc l1 l2) ∧ get_var 2 s = SOME (Word n) ∧ get_var 4 s = SOME (Word a1) ∧
    get_var 6 s = SOME (Word a2) ∧ get_var 8 s = SOME ret_val ⇒
    evaluate (ByteCopyAdd_code,s) =
    (SOME (Result (Loc l1 l2) [ret_val]),
     s with
     <|clock := s.clock − w2n n DIV 4; memory := m1; locals := LN; locals_size := SOME 0;
       stack_max :=
         if n <₊ 4w then s.stack_max
         else
           OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAdd_location s.stack_size))|>) -/
theorem CopyByteAdd_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (be : Prop) (n : word α) (a1 : word α) (a2 : word α) (m : word α → word_loc α) (dm : word α → Prop) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (s : wordSem.state α γ ffi) (m1 : word α → word_loc α) :
    word_copy_fwd be n a1 a2 m dm = some m1 ∧
        wordSem.state.memory s = m ∧
          wordSem.state.mdomain s = dm ∧
            wordSem.state.be s = be ∧
              good_dimindex α ∧
                (∃ md, lookup ByteCopyAdd_location (wordSem.state.code s) = some (5, ByteCopyAdd_code, md)) ∧
                  w2n n / 4 ≤ wordSem.state.clock s ∧
                    get_var 0 s = some (Loc l1 l2) ∧
                      get_var 2 s = some (Word n) ∧
                        get_var 4 s = some (Word a1) ∧ get_var 6 s = some (Word a2) ∧ get_var 8 s = some ret_val →
      evaluate (ByteCopyAdd_code, s) =
        (some (Result (Loc l1 l2) [ret_val]),
          { s with
            locals := LN, locals_size := some 0,
            stack_max :=
              if word_lo n (n2w 4) then wordSem.state.stack_max s
              else
                OPTION_MAP2 MAX (wordSem.state.stack_max s)
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                    (lookup ByteCopyAdd_location (wordSem.state.stack_size s))),
            memory := m1, clock := wordSem.state.clock s - w2n n / 4 }) := by
  replayed

/- HOL4: ∀be n a1 a2 m dm ret_val l1 l2 s m1.
    word_copy_bwd be n a1 a2 m dm = SOME m1 ∧ s.memory = m ∧ s.mdomain = dm ∧ (s.be ⇔ be) ∧ good_dimindex (:α) ∧
    (∃md. lookup ByteCopySub_location s.code = SOME (5,ByteCopySub_code,md)) ∧ w2n n DIV 4 ≤ s.clock ∧
    get_var 0 s = SOME (Loc l1 l2) ∧ get_var 2 s = SOME (Word n) ∧ get_var 4 s = SOME (Word a1) ∧
    get_var 6 s = SOME (Word a2) ∧ get_var 8 s = SOME ret_val ⇒
    evaluate (ByteCopySub_code,s) =
    (SOME (Result (Loc l1 l2) [ret_val]),
     s with
     <|clock := s.clock − w2n n DIV 4; memory := m1; locals := LN; locals_size := SOME 0;
       stack_max :=
         if n <₊ 4w then s.stack_max
         else
           OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopySub_location s.stack_size))|>) -/
theorem CopyByteSub_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (be : Prop) (n : word α) (a1 : word α) (a2 : word α) (m : word α → word_loc α) (dm : word α → Prop) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (s : wordSem.state α γ ffi) (m1 : word α → word_loc α) :
    word_copy_bwd be n a1 a2 m dm = some m1 ∧
        wordSem.state.memory s = m ∧
          wordSem.state.mdomain s = dm ∧
            wordSem.state.be s = be ∧
              good_dimindex α ∧
                (∃ md, lookup ByteCopySub_location (wordSem.state.code s) = some (5, ByteCopySub_code, md)) ∧
                  w2n n / 4 ≤ wordSem.state.clock s ∧
                    get_var 0 s = some (Loc l1 l2) ∧
                      get_var 2 s = some (Word n) ∧
                        get_var 4 s = some (Word a1) ∧ get_var 6 s = some (Word a2) ∧ get_var 8 s = some ret_val →
      evaluate (ByteCopySub_code, s) =
        (some (Result (Loc l1 l2) [ret_val]),
          { s with
            locals := LN, locals_size := some 0,
            stack_max :=
              if word_lo n (n2w 4) then wordSem.state.stack_max s
              else
                OPTION_MAP2 MAX (wordSem.state.stack_max s)
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                    (lookup ByteCopySub_location (wordSem.state.stack_size s))),
            memory := m1, clock := wordSem.state.clock s - w2n n / 4 }) := by
  replayed

/- HOL4: ∀s n a b ret_val l1 l2 final.
    good_dimindex (:α) ∧ get_vars [0; 2; 4; 6; 8] s = SOME [Loc l1 l2; Word n; Word a; Word b; ret_val] ∧
    (∃md. lookup ByteCopyAdd_location s.code = SOME (5,ByteCopyAdd_code,md)) ∧ w2n n DIV 4 < s.clock ∧
    word_copy_fwd s.be n a b s.memory s.mdomain = SOME final ⇒
    evaluate (Call NONE (SOME ByteCopyAdd_location) [0; 2; 4; 6; 8] NONE,s) =
    (SOME (Result (Loc l1 l2) [ret_val]),
     s with
     <|clock := s.clock − (w2n n DIV 4 + 1); memory := final; locals := LN; locals_size := SOME 0;
       stack_max :=
         OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAdd_location s.stack_size))|>) -/
theorem CopyByteAdd_call {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (s : wordSem.state α γ ffi) (n : word α) (a : word α) (b : word α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (final : word α → word_loc α) :
    good_dimindex α ∧
        wordSem.get_vars [0, 2, 4, 6, 8] s = some [Loc l1 l2, Word n, Word a, Word b, ret_val] ∧
          (∃ md, lookup ByteCopyAdd_location (wordSem.state.code s) = some (5, ByteCopyAdd_code, md)) ∧
            w2n n / 4 < wordSem.state.clock s ∧
              word_copy_fwd (wordSem.state.be s) n a b (wordSem.state.memory s) (wordSem.state.mdomain s) = some final →
      evaluate (Call none (some ByteCopyAdd_location) [0, 2, 4, 6, 8] none, s) =
        (some (Result (Loc l1 l2) [ret_val]),
          { s with
            locals := LN, locals_size := some 0,
            stack_max :=
              OPTION_MAP2 MAX (wordSem.state.stack_max s)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                  (lookup ByteCopyAdd_location (wordSem.state.stack_size s))),
            memory := final, clock := wordSem.state.clock s - (w2n n / 4 + 1) }) := by
  replayed

/- HOL4: ∀k n b actual model a d.
    0 < k ∧ byte_copy_memory_rel k (n DIV (3 * k)) b actual model ∧ (∀i j. (i + 1) * k ≤ n ∧ j * k < n + d ⇒ a + n2w (i * k) ≠ b + n2w (j * k)) ⇒
    ∀i. (i + 1) * k ≤ n ⇒ actual (a + n2w (i * k)) = model (a + n2w (i * k)) -/
theorem byte_copy_memory_rel_source {β α : Type} [Nonempty β] [Nonempty α] (k : Nat) (n : Nat) (b : word α) (actual : word α → β) (model : word α → β) (a : word α) (d : Nat) :
    (0 < k ∧
        byte_copy_memory_rel k (n / (3 * k)) b actual model ∧
          ∀ (i j : Nat), (i + 1) * k ≤ n ∧ j * k < n + d → ¬word_add a (n2w (i * k)) = word_add b (n2w (j * k))) →
      ∀ (i : Nat), (i + 1) * k ≤ n → actual (word_add a (n2w (i * k))) = model (word_add a (n2w (i * k))) := by
  replayed

/- HOL4: 0 < k ∧ 3 * k ≤ n ∧ byte_copy_loop_inv k n d a b m dm ⇒
  byte_copy_loop_inv k (n − 3 * k) d (a + n2w (3 * k)) (b + n2w (3 * k)) m⦇b + n2w (2 * k) ↦ Word out3; b + n2w k ↦ Word out2; b ↦ Word out1⦈ dm -/
theorem byte_copy_loop_inv_step {α : Type} [Nonempty α] (k : Nat) (n : Nat) (d : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (out3 : word α) (out2 : word α) (out1 : word α) :
    0 < k ∧ 3 * k ≤ n ∧ byte_copy_loop_inv k n d a b m dm →
      byte_copy_loop_inv k (n - 3 * k) d (word_add a (n2w (3 * k))) (word_add b (n2w (3 * k)))
        (UPDATE (word_add b (n2w (2 * k))) (Word out3) (UPDATE (word_add b (n2w k)) (Word out2) (UPDATE b (Word out1) m)))
        dm := by
  replayed

/- HOL4: get_vars [0; 2; 4; 6; 8; 10; 12; 14] s = SOME [Loc l1 l2; Word (n2w n); Word a; Word b; ret_val; carry; sh; back] ∧
  3 * k ≤ n ∧ s.clock ≠ 0 ∧ lookup ByteCopyLoop_location s.code = SOME (8,ByteCopyLoop_code c,md) ∧
  evaluate
    (ByteCopyLoop_code c,
     call_env
       [Loc l1 l2; Word (n2w (n − 3 * k)); Word (a + n2w (3 * k)); Word (b + n2w (3 * k)); ret_val; carry; sh; back]
       (lookup ByteCopyLoop_location s.stack_size) (dec_clock s)) = (SOME (Result (Loc l1 l2) [ret_val]),out) ⇒
  evaluate
    (list_Seq
       [Assign 2 (Op Sub [Var 2; Const (&(3 * k))]); Assign 4 (Op Add [Var 4; Const (&(3 * k))]);
        Assign 6 (Op Add [Var 6; Const (&(3 * k))]);
        Call NONE (SOME ByteCopyLoop_location) [0; 2; 4; 6; 8; 10; 12; 14] NONE],s) =
  (SOME (Result (Loc l1 l2) [ret_val]),out) -/
theorem evaluate_ByteCopyLoop_next {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (s : wordSem.state α β γ) (l1 : Nat) (l2 : Nat) (n : Nat) (a : word α) (b : word α) (ret_val : word_loc α) (carry : word_loc α) (sh : word_loc α) (back : word_loc α) (k : Nat) (c : config) (md : metadata) (out : wordSem.state α β γ) :
    wordSem.get_vars [0, 2, 4, 6, 8, 10, 12, 14] s =
          some [Loc l1 l2, Word (n2w n), Word a, Word b, ret_val, carry, sh, back] ∧
        3 * k ≤ n ∧
          ¬wordSem.state.clock s = 0 ∧
            lookup ByteCopyLoop_location (wordSem.state.code s) = some (8, ByteCopyLoop_code c, md) ∧
              evaluate
                  (ByteCopyLoop_code c,
                    call_env
                      [Loc l1 l2, Word (n2w (n - 3 * k)), Word (word_add a (n2w (3 * k))),
                        Word (word_add b (n2w (3 * k))), ret_val, carry, sh, back]
                      (lookup ByteCopyLoop_location (wordSem.state.stack_size s)) (dec_clock s)) =
                (some (Result (Loc l1 l2) [ret_val]), out) →
      evaluate
          (list_Seq
              [Assign 2 (Op asm.Sub [Var 2, Const (int_of_num (3 * k))]),
                Assign 4 (Op asm.Add [Var 4, Const (int_of_num (3 * k))]),
                Assign 6 (Op asm.Add [Var 6, Const (int_of_num (3 * k))]),
                Call none (some ByteCopyLoop_location) [0, 2, 4, 6, 8, 10, 12, 14] none],
            s) =
        (some (Result (Loc l1 l2) [ret_val]), out) := by
  replayed

/- HOL4: ∀n a b m dm i be value.
    good_dimindex (:α) ∧ byte_copy_range_inv n a b m dm ∧ i < n ⇒
    ∃updated.
      mem_store_byte_aux m dm be (b + n2w i) value = SOME updated ∧ byte_copy_range_inv n a b updated dm ∧
      ∀j. j < n ⇒ mem_load_byte_aux updated dm be (a + n2w j) = mem_load_byte_aux m dm be (a + n2w j) -/
theorem byte_copy_range_inv_store {α : Type} [Nonempty α] (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (i : Nat) (be : Prop) (value : word (Fin 8)) :
    good_dimindex α ∧ byte_copy_range_inv n a b m dm ∧ i < n →
      ∃ updated,
        mem_store_byte_aux m dm be (word_add b (n2w i)) value = some updated ∧
          byte_copy_range_inv n a b updated dm ∧
            ∀ (j : Nat),
              j < n →
                mem_load_byte_aux updated dm be (word_add a (n2w j)) = mem_load_byte_aux m dm be (word_add a (n2w j)) := by
  replayed

/- HOL4: ∀n a b m dm i be. byte_copy_range_inv n a b m dm ∧ i < n ⇒ ∃value. mem_load_byte_aux m dm be (a + n2w i) = SOME value -/
theorem byte_copy_range_inv_load {α : Type} [Nonempty α] (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (i : Nat) (be : Prop) :
    byte_copy_range_inv n a b m dm ∧ i < n → ∃ value, mem_load_byte_aux m dm be (word_add a (n2w i)) = some value := by
  hol4 ⟨n a b m dm i be⟩ (rpt gen_tac
  \\ strip_tac
  \\ fs [byte_copy_range_inv_def]
  \\ qpat_x_assum (∀ j, j < n → _) (qspecl_then [i] mp_tac)
  \\ impl_tac
  >- qpat_x_assum (i < n) irule
  \\ disch_then assume_tac
  \\ fs [isWord_exists, wordSem.mem_load_byte_aux_def])

/- HOL4: ∀n a b m dm skip_bytes. byte_copy_range_inv n a b m dm ∧ skip_bytes ≤ n ⇒ byte_copy_range_inv (n − skip_bytes) (a + n2w skip_bytes) (b + n2w skip_bytes) m dm -/
theorem byte_copy_range_inv_suffix {α : Type} [Nonempty α] (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (skip_bytes : Nat) :
    byte_copy_range_inv n a b m dm ∧ skip_bytes ≤ n →
      byte_copy_range_inv (n - skip_bytes) (word_add a (n2w skip_bytes)) (word_add b (n2w skip_bytes)) m dm := by
  replayed

/- HOL4: byte_copy_seq be n a b m dm =
  if n = 0 then SOME m
  else
    OPTION_BIND (mem_load_byte_aux m dm be a)
      (λvalue. OPTION_BIND (mem_store_byte_aux m dm be b value) (λupdated. byte_copy_seq be (n − 1) (a + 1w) (b + 1w) updated dm)) -/
theorem byte_copy_seq_unfold {α : Type} [Nonempty α] (be : Prop) (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    byte_copy_seq be n a b m dm =
      if n = 0 then some m
      else
        OPTION_BIND (mem_load_byte_aux m dm be a) fun value =>
          OPTION_BIND (mem_store_byte_aux m dm be b value) fun updated =>
            byte_copy_seq be (n - 1) (word_add a (n2w 1)) (word_add b (n2w 1)) updated dm := by
  hol4 ⟨⟩ (Cases_on n
  \\ simp_ [byte_copy_seq_def])

/- HOL4: ∀n be a b m dm. good_dimindex (:α) ∧ n < dimword (:α) ∧ byte_copy_range_inv n a b m dm ⇒ word_copy_fwd be (n2w n) a b m dm = byte_copy_seq be n a b m dm -/
theorem word_copy_fwd_byte_copy_seq {α : Type} [Nonempty α] (n : Nat) (be : Prop) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    good_dimindex α ∧ n < dimword α ∧ byte_copy_range_inv n a b m dm →
      word_copy_fwd be (n2w n) a b m dm = byte_copy_seq be n a b m dm := by
  replayed

/- HOL4: ∀n a b m dm be value updated.
    good_dimindex (:α) ∧ 0 < n ∧ n < dimword (:α) ∧ byte_copy_range_inv n a b m dm ∧ mem_load_byte_aux m dm be a = SOME value ∧
    mem_store_byte_aux m dm be b value = SOME updated ⇒
    byte_copy_range_inv (n − 1) (a + 1w) (b + 1w) updated dm ∧ word_copy_fwd be (n2w n) a b m dm = word_copy_fwd be (n2w (n − 1)) (a + 1w) (b + 1w) updated dm -/
theorem word_copy_fwd_step_byte {α : Type} [Nonempty α] (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (value : word (Fin 8)) (updated : word α → word_loc α) :
    good_dimindex α ∧
        0 < n ∧
          n < dimword α ∧
            byte_copy_range_inv n a b m dm ∧
              mem_load_byte_aux m dm be a = some value ∧ mem_store_byte_aux m dm be b value = some updated →
      byte_copy_range_inv (n - 1) (word_add a (n2w 1)) (word_add b (n2w 1)) updated dm ∧
        word_copy_fwd be (n2w n) a b m dm =
          word_copy_fwd be (n2w (n - 1)) (word_add a (n2w 1)) (word_add b (n2w 1)) updated dm := by
  replayed

/- HOL4: ∀k a. good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_aligned a ⇒ ∀i. byte_align (a + n2w (i * k)) = a + n2w (i * k) -/
theorem byte_align_add_words {α : Type} [Nonempty α] (k : Nat) (a : word α) :
    good_dimindex α ∧ k = dimindex α / 8 ∧ byte_aligned a →
      ∀ (i : Nat), byte_align (word_add a (n2w (i * k))) = word_add a (n2w (i * k)) := by
  hol4 ⟨k a⟩ (rpt gen_tac
  \\ strip_tac
  \\ gen_tac
  \\ hol_have (0 < k) by_ fs [good_dimindex_def]
  \\ with_thm byte_align_add_offset (qspecl_then [a, i * k] mp_tac)
  \\ impl_tac
  >- simp_ []
  \\ qpat_x_assum (k = dimindex (α) / 8) (gsym rewrite_with)
  \\ simp_ [MULT_DIV])

/- HOL4: ∀k n d a b m dm.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ 0 < n ∧ d < k ∧ byte_aligned a ∧ byte_aligned b ∧ byte_copy_range_inv n a (b + n2w d) m dm ⇒
    byte_copy_loop_inv k n d a b m dm -/
theorem byte_copy_range_inv_loop {α : Type} [Nonempty α] (k : Nat) (n : Nat) (d : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    good_dimindex α ∧
        k = dimindex α / 8 ∧
          0 < n ∧ d < k ∧ byte_aligned a ∧ byte_aligned b ∧ byte_copy_range_inv n a (word_add b (n2w d)) m dm →
      byte_copy_loop_inv k n d a b m dm := by
  replayed

/- HOL4: ∀k d m b old be.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ d < k ∧ m b = Word old ⇒
    (let
       hi = if be then old ⋙ (8 * (k − d)) else old ≪ (8 * (k − d));
       carry = if d = 0 then 0w else old && if be then -1w ≪ (8 * (k − d)) else -1w ⋙ (8 * (k − d))
     in
       (if d = 0 then 0w else if be then hi ≪ (8 * (k − d)) else hi ⋙ (8 * (k − d))) = carry ∧ byte_copy_flush be d carry b m = m) -/
theorem byte_copy_initial_carry {α : Type} [Nonempty α] (k : Nat) (d : Nat) (m : word α → word_loc α) (b : word α) (old : word α) (be : Prop) :
    good_dimindex α ∧ k = dimindex α / 8 ∧ d < k ∧ m b = Word old →
      let hi := if be then word_lsr old (8 * (k - d)) else word_lsl old (8 * (k - d));
      let carry :=
        if d = 0 then n2w 0
        else
          word_and old
            (if be then word_lsl (word_2comp (n2w 1)) (8 * (k - d)) else word_lsr (word_2comp (n2w 1)) (8 * (k - d)));
      (if d = 0 then n2w 0 else if be then word_lsl hi (8 * (k - d)) else word_lsr hi (8 * (k - d))) = carry ∧
        byte_copy_flush be d carry b m = m := by
  replayed

/- HOL4: ∀k d b.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ d = w2n b MOD k ⇒
    b && n2w (k − 1) = n2w d ∧ b && -n2w k = byte_align b ∧ b = byte_align b + n2w d ∧ (d = 0 ⇔ byte_aligned b) ∧ d < k ∧ 8 * d < dimindex (:α) ∧
    8 * d < dimword (:α) ∧ 8 * (k − d) = dimindex (:α) − 8 * d -/
theorem byte_copy_align_address {α : Type} [Nonempty α] (k : Nat) (d : Nat) (b : word α) :
    good_dimindex α ∧ k = dimindex α / 8 ∧ d = w2n b % k →
      word_and b (n2w (k - 1)) = n2w d ∧
        word_and b (word_2comp (n2w k)) = byte_align b ∧
          b = word_add (byte_align b) (n2w d) ∧
            (d = 0) = byte_aligned b ∧ d < k ∧ 8 * d < dimindex α ∧ 8 * d < dimword α ∧ 8 * (k - d) = dimindex α - 8 * d := by
  replayed

/- HOL4: ∀c k d b s l1 l2 n a ret_val old md out.
    good_dimindex (:α) ∧ dimindex (:α) = arch_width_bits c.arch_width ∧ k = arch_bytes c.arch_width ∧ d = w2n b MOD k ∧
    get_vars [0; 2; 4; 6; 8] s = SOME [Loc l1 l2; Word n; Word a; Word b; ret_val] ∧
    (d ≠ 0 ⇒ byte_align b ∈ s.mdomain ∧ s.memory (byte_align b) = Word old) ∧ s.clock ≠ 0 ∧
    lookup ByteCopyLoop_location s.code = SOME (8,ByteCopyLoop_code c,md) ⇒
    (let
       carry = if d = 0 then 0w else old && if c.be then -1w ≪ (8 * (k − d)) else -1w ⋙ (8 * (k − d));
       back = if d = 0 then 0 else 8 * (k − d);
       callee =
         call_env
           [Loc l1 l2; Word n; Word a; Word (byte_align b); ret_val; Word carry; Word (n2w (8 * d)); Word (n2w back)]
           (lookup ByteCopyLoop_location s.stack_size) (dec_clock s)
     in
       evaluate (ByteCopyLoop_code c,callee) = (SOME (Result (Loc l1 l2) [ret_val]),out) ⇒
       evaluate
         (list_Seq
            [Assign 12 (ShiftN Lsl (Op And [Var 6; Const (&arch_bytes c.arch_width − 1)]) 3);
             Assign 14 (Op Sub [Const (&arch_width_bits c.arch_width); Var 12]);
             If Equal 12 (Imm 0) (list_Seq [Assign 10 FALSE_CONST; Assign 14 FALSE_CONST])
               (list_Seq
                  [Assign 6 (Op And [Var 6; Const (-&arch_bytes c.arch_width)]);
                   Assign 10 (Op And [Load (Var 6); Shift (if c.be then Lsl else Lsr) (Const (-1)) (Var 14)])]);
             Call NONE (SOME ByteCopyLoop_location) [0; 2; 4; 6; 8; 10; 12; 14] NONE],s) =
       (SOME (Result (Loc l1 l2) [ret_val]),out)) -/
theorem evaluate_ByteCopyAlign_start {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (k : Nat) (d : Nat) (b : word α) (s : wordSem.state α β γ) (l1 : Nat) (l2 : Nat) (n : word α) (a : word α) (ret_val : word_loc α) (old : word α) (md : metadata) (out : wordSem.state α β γ) :
    good_dimindex α ∧
        dimindex α = arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) ∧
          k = arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) ∧
            d = w2n b % k ∧
              wordSem.get_vars [0, 2, 4, 6, 8] s = some [Loc l1 l2, Word n, Word a, Word b, ret_val] ∧
                (¬d = 0 →
                    IN (byte_align b) (wordSem.state.mdomain s) ∧ wordSem.state.memory s (byte_align b) = Word old) ∧
                  ¬wordSem.state.clock s = 0 ∧
                    lookup ByteCopyLoop_location (wordSem.state.code s) = some (8, ByteCopyLoop_code c, md) →
      let carry :=
        if d = 0 then n2w 0
        else
          word_and old
            (if data_to_word.recordtype.config.seldef.be c then word_lsl (word_2comp (n2w 1)) (8 * (k - d))
            else word_lsr (word_2comp (n2w 1)) (8 * (k - d)));
      let back := if d = 0 then 0 else 8 * (k - d);
      let callee :=
        call_env
          [Loc l1 l2, Word n, Word a, Word (byte_align b), ret_val, Word carry, Word (n2w (8 * d)), Word (n2w back)]
          (lookup ByteCopyLoop_location (wordSem.state.stack_size s)) (dec_clock s);
      evaluate (ByteCopyLoop_code c, callee) = (some (Result (Loc l1 l2) [ret_val]), out) →
        evaluate
            (list_Seq
                [Assign 12
                    (Shift Lsl
                      (Op asm.And
                        [Var 6,
                          Const
                            (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)) -
                              int_of_num 1)])
                      (Const (int_of_num 3))),
                  Assign 14
                    (Op asm.Sub
                      [Const (int_of_num (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c))),
                        Var 12]),
                  If asm.Equal 12 (Imm (int_of_num 0))
                    (list_Seq [Assign 10 (Const (int_of_num 0)), Assign 14 (Const (int_of_num 0))])
                    (list_Seq
                      [Assign 6
                          (Op asm.And
                            [Var 6,
                              Const (-int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)))]),
                        Assign 10
                          (Op asm.And
                            [Load (Var 6),
                              Shift (if data_to_word.recordtype.config.seldef.be c then Lsl else Lsr)
                                (Const (-int_of_num 1)) (Var 14)])]),
                  Call none (some ByteCopyLoop_location) [0, 2, 4, 6, 8, 10, 12, 14] none],
              s) =
          (some (Result (Loc l1 l2) [ret_val]), out) := by
  replayed

/- HOL4: byte_copy_memory_rel k blocks base actual model ⇒ byte_copy_memory_rel k blocks base actual⦇p ↦ value⦈ model⦇p ↦ value⦈ -/
theorem byte_copy_memory_rel_update {β α : Type} [Nonempty β] [Nonempty α] (k : Nat) (blocks : Nat) (base : word α) (actual : word α → β) (model : word α → β) (p : word α) (value : β) :
    byte_copy_memory_rel k blocks base actual model →
      byte_copy_memory_rel k blocks base (UPDATE p value actual) (UPDATE p value model) := by
  hol4 ⟨⟩ (rw_ [byte_copy_memory_rel_def, APPLY_UPDATE_THM]
  \\ rpt CASE_TAC
  \\ fs [])

/- HOL4: ∀k a. good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ⇒ (a && n2w (k − 1) = 0w ⇔ byte_aligned a) -/
theorem byte_copy_aligned_test {α : Type} [Nonempty α] (k : Nat) (a : word α) :
    good_dimindex α ∧ k = dimindex α / 8 → (word_and a (n2w (k - 1)) = n2w 0) = byte_aligned a := by
  replayed

/- HOL4: ∀s n a b ret_val l1 l2 value updated c md out.
    good_dimindex (:α) ∧ 0 < n ∧ get_vars [0; 2; 4; 6; 8] s = SOME [Loc l1 l2; Word (n2w n); Word a; Word b; ret_val] ∧
    mem_load_byte_aux s.memory s.mdomain s.be a = SOME value ∧
    mem_store_byte_aux s.memory s.mdomain s.be b value = SOME updated ∧ s.clock ≠ 0 ∧
    lookup ByteCopyAlign_location s.code = SOME (5,ByteCopyAlign_code c,md) ∧
    evaluate
      (ByteCopyAlign_code c,
       call_env [Loc l1 l2; Word (n2w (n − 1)); Word (a + 1w); Word (b + 1w); ret_val]
         (lookup ByteCopyAlign_location s.stack_size) (s with <|clock := s.clock − 1; memory := updated|>)) =
    (SOME (Result (Loc l1 l2) [ret_val]),out) ⇒
    evaluate
      (list_Seq
         [Inst (Mem Load8 1 (Addr 4 0)); Inst (Mem Store8 1 (Addr 6 0)); Assign 2 (Op Sub [Var 2; Const 1]);
          Assign 4 (Op Add [Var 4; Const 1]); Assign 6 (Op Add [Var 6; Const 1]);
          Call NONE (SOME ByteCopyAlign_location) [0; 2; 4; 6; 8] NONE],s) = (SOME (Result (Loc l1 l2) [ret_val]),out) -/
theorem evaluate_ByteCopyAlign_byte {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (s : wordSem.state α β γ) (n : Nat) (a : word α) (b : word α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (value : word (Fin 8)) (updated : word α → word_loc α) (c : config) (md : metadata) (out : wordSem.state α β γ) :
    good_dimindex α ∧
        0 < n ∧
          wordSem.get_vars [0, 2, 4, 6, 8] s = some [Loc l1 l2, Word (n2w n), Word a, Word b, ret_val] ∧
            mem_load_byte_aux (wordSem.state.memory s) (wordSem.state.mdomain s) (wordSem.state.be s) a = some value ∧
              mem_store_byte_aux (wordSem.state.memory s) (wordSem.state.mdomain s) (wordSem.state.be s) b value =
                  some updated ∧
                ¬wordSem.state.clock s = 0 ∧
                  lookup ByteCopyAlign_location (wordSem.state.code s) = some (5, ByteCopyAlign_code c, md) ∧
                    evaluate
                        (ByteCopyAlign_code c,
                          call_env
                            [Loc l1 l2, Word (n2w (n - 1)), Word (word_add a (n2w 1)), Word (word_add b (n2w 1)), ret_val]
                            (lookup ByteCopyAlign_location (wordSem.state.stack_size s))
                            { s with memory := updated, clock := wordSem.state.clock s - 1 }) =
                      (some (Result (Loc l1 l2) [ret_val]), out) →
      evaluate
          (list_Seq
              [Inst (Mem Load8 1 (Addr 4 (int_of_num 0))), Inst (Mem Store8 1 (Addr 6 (int_of_num 0))),
                Assign 2 (Op asm.Sub [Var 2, Const (int_of_num 1)]), Assign 4 (Op asm.Add [Var 4, Const (int_of_num 1)]),
                Assign 6 (Op asm.Add [Var 6, Const (int_of_num 1)]),
                Call none (some ByteCopyAlign_location) [0, 2, 4, 6, 8] none],
            s) =
        (some (Result (Loc l1 l2) [ret_val]), out) := by
  replayed

/- HOL4: ∀k n prefix_bytes a b actual model dm be final.
    good_dimindex (:α) ∧ n < dimword (:α) ∧ 0 < prefix_bytes ∧ prefix_bytes ≤ n ∧ byte_copy_align_inv k n prefix_bytes a b actual model dm ∧
    word_copy_fwd be (n2w n) a b model dm = SOME final ⇒
    ∃value actual_after model_after.
      mem_load_byte_aux actual dm be a = SOME value ∧ mem_store_byte_aux actual dm be b value = SOME actual_after ∧
      byte_copy_align_inv k (n − 1) (prefix_bytes − 1) (a + 1w) (b + 1w) actual_after model_after dm ∧
      word_copy_fwd be (n2w (n − 1)) (a + 1w) (b + 1w) model_after dm = SOME final -/
theorem byte_copy_align_step {α : Type} [Nonempty α] (k : Nat) (n : Nat) (prefix_bytes : Nat) (a : word α) (b : word α) (actual : word α → word_loc α) (model : word α → word_loc α) (dm : word α → Prop) (be : Prop) (final : word α → word_loc α) :
    good_dimindex α ∧
        n < dimword α ∧
          0 < prefix_bytes ∧
            prefix_bytes ≤ n ∧
              byte_copy_align_inv k n prefix_bytes a b actual model dm ∧
                word_copy_fwd be (n2w n) a b model dm = some final →
      ∃ value actual_after model_after,
        mem_load_byte_aux actual dm be a = some value ∧
          mem_store_byte_aux actual dm be b value = some actual_after ∧
            byte_copy_align_inv k (n - 1) (prefix_bytes - 1) (word_add a (n2w 1)) (word_add b (n2w 1)) actual_after
                model_after dm ∧
              word_copy_fwd be (n2w (n - 1)) (word_add a (n2w 1)) (word_add b (n2w 1)) model_after dm = some final := by
  replayed

/- HOL4: ∀n c k d a b hi ret_val l1 l2 s model final smx.
    good_dimindex (:α) ∧ dimindex (:α) = arch_width_bits c.arch_width ∧ k = dimindex (:α) DIV 8 ∧ (c.be ⇔ s.be) ∧
    n < dimword (:α) ∧ d < k ∧ byte_aligned a ∧ byte_aligned b ∧ byte_copy_loop_inv k n d a b model s.mdomain ∧
    byte_copy_memory_rel k (n DIV (3 * k)) b s.memory model ∧
    (∃md. lookup ByteCopyLoop_location s.code = SOME (8,ByteCopyLoop_code c,md)) ∧
    (∃md. lookup ByteCopyAdd_location s.code = SOME (5,ByteCopyAdd_code,md)) ∧ option_le s.stack_max smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyLoop_location s.stack_size)) smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAdd_location s.stack_size)) smx ∧ n + 1 ≤ s.clock ∧
    get_var 0 s = SOME (Loc l1 l2) ∧ get_var 2 s = SOME (Word (n2w n)) ∧ get_var 4 s = SOME (Word a) ∧
    get_var 6 s = SOME (Word b) ∧ get_var 8 s = SOME ret_val ∧
    get_var 10 s = SOME (Word (if d = 0 then 0w else if c.be then hi ≪ (8 * (k − d)) else hi ⋙ (8 * (k − d)))) ∧
    get_var 12 s = SOME (Word (n2w (8 * d))) ∧ get_var 14 s = SOME (Word (n2w (if d = 0 then 0 else 8 * (k − d)))) ∧
    word_copy_fwd s.be (n2w n) a (b + n2w d)
      (byte_copy_flush s.be d (if d = 0 then 0w else if c.be then hi ≪ (8 * (k − d)) else (hi ⋙ (8 * (k − d)))) b model)
      s.mdomain = SOME final ⇒
    ∃remaining_clock used_stack.
      remaining_clock ≤ s.clock ∧ option_le used_stack smx ∧
      evaluate (ByteCopyLoop_code c,s) =
      (SOME (Result (Loc l1 l2) [ret_val]),
       s with
       <|clock := remaining_clock; memory := final; locals := LN; locals_size := SOME 0; stack_max := used_stack|>) -/
theorem CopyByteLoop_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (n : Nat) (c : config) (k : Nat) (d : Nat) (a : word α) (b : word α) (hi : word α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (s : wordSem.state α γ ffi) (model : word α → word_loc α) (final : word α → word_loc α) (smx : Option Nat) :
    good_dimindex α ∧
        dimindex α = arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) ∧
          k = dimindex α / 8 ∧
            data_to_word.recordtype.config.seldef.be c = wordSem.state.be s ∧
              n < dimword α ∧
                d < k ∧
                  byte_aligned a ∧
                    byte_aligned b ∧
                      byte_copy_loop_inv k n d a b model (wordSem.state.mdomain s) ∧
                        byte_copy_memory_rel k (n / (3 * k)) b (wordSem.state.memory s) model ∧
                          (∃ md,
                              lookup ByteCopyLoop_location (wordSem.state.code s) = some (8, ByteCopyLoop_code c, md)) ∧
                            (∃ md, lookup ByteCopyAdd_location (wordSem.state.code s) = some (5, ByteCopyAdd_code, md)) ∧
                              option_le (wordSem.state.stack_max s) smx ∧
                                option_le
                                    (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                      (lookup ByteCopyLoop_location (wordSem.state.stack_size s)))
                                    smx ∧
                                  option_le
                                      (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                        (lookup ByteCopyAdd_location (wordSem.state.stack_size s)))
                                      smx ∧
                                    n + 1 ≤ wordSem.state.clock s ∧
                                      get_var 0 s = some (Loc l1 l2) ∧
                                        get_var 2 s = some (Word (n2w n)) ∧
                                          get_var 4 s = some (Word a) ∧
                                            get_var 6 s = some (Word b) ∧
                                              get_var 8 s = some ret_val ∧
                                                get_var 10 s =
                                                    some
                                                      (Word
                                                        (if d = 0 then n2w 0
                                                        else
                                                          if data_to_word.recordtype.config.seldef.be c then
                                                            word_lsl hi (8 * (k - d))
                                                          else word_lsr hi (8 * (k - d)))) ∧
                                                  get_var 12 s = some (Word (n2w (8 * d))) ∧
                                                    get_var 14 s = some (Word (n2w (if d = 0 then 0 else 8 * (k - d)))) ∧
                                                      word_copy_fwd (wordSem.state.be s) (n2w n) a (word_add b (n2w d))
                                                          (byte_copy_flush (wordSem.state.be s) d
                                                            (if d = 0 then n2w 0
                                                            else
                                                              if data_to_word.recordtype.config.seldef.be c then
                                                                word_lsl hi (8 * (k - d))
                                                              else word_lsr hi (8 * (k - d)))
                                                            b model)
                                                          (wordSem.state.mdomain s) =
                                                        some final →
      ∃ remaining_clock used_stack,
        remaining_clock ≤ wordSem.state.clock s ∧
          option_le used_stack smx ∧
            evaluate (ByteCopyLoop_code c, s) =
              (some (Result (Loc l1 l2) [ret_val]),
                { s with
                  locals := LN, locals_size := some 0, stack_max := used_stack, memory := final,
                  clock := remaining_clock }) := by
  replayed

/- HOL4: ∀n c k prefix_bytes a b ret_val l1 l2 s model final smx.
    good_dimindex (:α) ∧ dimindex (:α) = arch_width_bits c.arch_width ∧ k = dimindex (:α) DIV 8 ∧ (c.be ⇔ s.be) ∧
    n < dimword (:α) ∧ byte_copy_align_inv k n prefix_bytes a b s.memory model s.mdomain ∧
    (∃md. lookup ByteCopyAlign_location s.code = SOME (5,ByteCopyAlign_code c,md)) ∧
    (∃md. lookup ByteCopyLoop_location s.code = SOME (8,ByteCopyLoop_code c,md)) ∧
    (∃md. lookup ByteCopyAdd_location s.code = SOME (5,ByteCopyAdd_code,md)) ∧ option_le s.stack_max smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAlign_location s.stack_size)) smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyLoop_location s.stack_size)) smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAdd_location s.stack_size)) smx ∧ n + 2 ≤ s.clock ∧
    get_vars [0; 2; 4; 6; 8] s = SOME [Loc l1 l2; Word (n2w n); Word a; Word b; ret_val] ∧
    word_copy_fwd s.be (n2w n) a b model s.mdomain = SOME final ⇒
    ∃remaining_clock used_stack.
      remaining_clock ≤ s.clock ∧ option_le used_stack smx ∧
      evaluate (ByteCopyAlign_code c,s) =
      (SOME (Result (Loc l1 l2) [ret_val]),
       s with
       <|clock := remaining_clock; memory := final; locals := LN; locals_size := SOME 0; stack_max := used_stack|>) -/
theorem CopyByteAlign_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (c : config) (k : Nat) (prefix_bytes : Nat) (a : word α) (b : word α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (s : wordSem.state α β γ) (model : word α → word_loc α) (final : word α → word_loc α) (smx : Option Nat) :
    good_dimindex α ∧
        dimindex α = arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) ∧
          k = dimindex α / 8 ∧
            data_to_word.recordtype.config.seldef.be c = wordSem.state.be s ∧
              n < dimword α ∧
                byte_copy_align_inv k n prefix_bytes a b (wordSem.state.memory s) model (wordSem.state.mdomain s) ∧
                  (∃ md, lookup ByteCopyAlign_location (wordSem.state.code s) = some (5, ByteCopyAlign_code c, md)) ∧
                    (∃ md, lookup ByteCopyLoop_location (wordSem.state.code s) = some (8, ByteCopyLoop_code c, md)) ∧
                      (∃ md, lookup ByteCopyAdd_location (wordSem.state.code s) = some (5, ByteCopyAdd_code, md)) ∧
                        option_le (wordSem.state.stack_max s) smx ∧
                          option_le
                              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                (lookup ByteCopyAlign_location (wordSem.state.stack_size s)))
                              smx ∧
                            option_le
                                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                  (lookup ByteCopyLoop_location (wordSem.state.stack_size s)))
                                smx ∧
                              option_le
                                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                    (lookup ByteCopyAdd_location (wordSem.state.stack_size s)))
                                  smx ∧
                                n + 2 ≤ wordSem.state.clock s ∧
                                  wordSem.get_vars [0, 2, 4, 6, 8] s =
                                      some [Loc l1 l2, Word (n2w n), Word a, Word b, ret_val] ∧
                                    word_copy_fwd (wordSem.state.be s) (n2w n) a b model (wordSem.state.mdomain s) =
                                      some final →
      ∃ remaining_clock used_stack,
        remaining_clock ≤ wordSem.state.clock s ∧
          option_le used_stack smx ∧
            evaluate (ByteCopyAlign_code c, s) =
              (some (Result (Loc l1 l2) [ret_val]),
                { s with
                  locals := LN, locals_size := some 0, stack_max := used_stack, memory := final,
                  clock := remaining_clock }) := by
  replayed

/- HOL4: ∀n b a. n < dimword (:α) ∧ n ≤ w2n (b − a) ∧ n ≤ w2n (a − b) ⇒ ∀i j. i < n ∧ j < n ⇒ a + n2w i ≠ b + n2w j -/
theorem byte_copy_ranges_disjoint {α : Type} [Nonempty α] (n : Nat) (b : word α) (a : word α) :
    n < dimword α ∧ n ≤ w2n (word_sub b a) ∧ n ≤ w2n (word_sub a b) →
      ∀ (i j : Nat), i < n ∧ j < n → ¬word_add a (n2w i) = word_add b (n2w j) := by
  hol4 ⟨n b a⟩ (rpt gen_tac
  \\ rpt strip_tac
  \\ hol_have (b - a = n2w i - n2w j ∧ a - b = n2w j - n2w i) by_ (qpat_x_assum (a + n2w i = b + n2w j) mp_tac
   \\ rewrite_tac [WORD_EQ_SUB_LADD, GSYM WORD_ADD_SUB_SYM, WORD_EQ_SUB_RADD]
   \\ simp_ [WORD_ADD_COMM])
  \\ Cases_on (j ≤ i)
  >- (hol_have (i - j < dimword (α)) by_ decide_tac
   \\ hol_have (w2n (b - a) = i - j) by_ simp_ [GSYM n2w_sub, w2n_n2w, LESS_MOD]
   \\ decide_tac)
  \\ hol_have (i ≤ j ∧ j - i < dimword (α)) by_ decide_tac
  \\ hol_have (w2n (a - b) = j - i) by_ simp_ [GSYM n2w_sub, w2n_n2w, LESS_MOD]
  \\ decide_tac)

/- HOL4: ∀k a.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ⇒
    ∃prefix_bytes. prefix_bytes < k ∧ byte_aligned (a + n2w prefix_bytes) ∧ ∀i. i < prefix_bytes ⇒ ¬byte_aligned (a + n2w i) -/
theorem byte_copy_align_prefix {α : Type} [Nonempty α] (k : Nat) (a : word α) :
    good_dimindex α ∧ k = dimindex α / 8 →
      ∃ prefix_bytes,
        prefix_bytes < k ∧
          byte_aligned (word_add a (n2w prefix_bytes)) ∧
            ∀ (i : Nat), i < prefix_bytes → ¬byte_aligned (word_add a (n2w i)) := by
  replayed

/- HOL4: ∀k n a b m dm. good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_copy_range_inv n a b m dm ⇒ ∃prefix_bytes. byte_copy_align_inv k n prefix_bytes a b m m dm -/
theorem byte_copy_align_initial {α : Type} [Nonempty α] (k : Nat) (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    good_dimindex α ∧ k = dimindex α / 8 ∧ byte_copy_range_inv n a b m dm →
      ∃ prefix_bytes, byte_copy_align_inv k n prefix_bytes a b m m dm := by
  hol4 ⟨k n a b m dm⟩ (rpt gen_tac
  \\ strip_tac
  \\ with_thm byte_copy_align_prefix (qspecl_then [k, a] mp_tac)
  \\ impl_tac
  >- (conj_tac
   \\ first_x_assum irule)
  \\ disch_then (choose prefix_bytes assume_tac)
  \\ qexists_tac (prefix_bytes)
  \\ simp_ [byte_copy_align_inv_def, byte_copy_memory_rel_refl])

/- HOL4: ∀n b a m dm be.
    n < dimword (:α) ∧ n ≤ w2n (b − a) ∧ n ≤ w2n (a − b) ∧
    (∀i. i < n ⇒ IS_SOME (mem_load_byte_aux m dm be (a + n2w i)) ∧ IS_SOME (mem_load_byte_aux m dm be (b + n2w i))) ⇒
    byte_copy_range_inv n a b m dm -/
theorem byte_copy_range_inv_from_loads {α : Type} [Nonempty α] (n : Nat) (b : word α) (a : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) :
    (n < dimword α ∧
        n ≤ w2n (word_sub b a) ∧
          n ≤ w2n (word_sub a b) ∧
            ∀ (i : Nat),
              i < n →
                IS_SOME (mem_load_byte_aux m dm be (word_add a (n2w i))) ∧
                  IS_SOME (mem_load_byte_aux m dm be (word_add b (n2w i)))) →
      byte_copy_range_inv n a b m dm := by
  hol4 ⟨n b a m dm be⟩ (rpt gen_tac
  \\ strip_tac
  \\ rewrite_tac [byte_copy_range_inv_def]
  \\ conj_tac
  >- (qx_gen_tac i
   \\ strip_tac
   \\ qpat_x_assum (∀ j, j < n → _) (qspecl_then [i] mp_tac)
   \\ simp_ []
   \\ namedCases_on (m (byte_align (a + n2w i))) ["source_word", "source_l1 source_l2"]
   \\ namedCases_on (m (byte_align (b + n2w i))) ["target_word", "target_l1 target_l2"]
   \\ gvs [wordSem.mem_load_byte_aux_def, wordSem.isWord_def, AllCaseEqs]
   \\ Cases_on (byte_align (a + n2w i) ∈ₕ dm)
   \\ Cases_on (byte_align (b + n2w i) ∈ₕ dm)
   \\ simp_ [])
  \\ with_thm byte_copy_ranges_disjoint (qspecl_then [n, b, a] mp_tac)
  \\ impl_tac
  >- (rpt conj_tac
   \\ first_x_assum irule)
  \\ simp_ [])

/- HOL4: ∀offset ys value tail.
    offset < LENGTH ys ⇒
    TAKE (offset + 1) ys❲offset ↦ value❳ ++ tail ++ DROP (offset + 1 + LENGTH tail) ys❲offset ↦ value❳ =
    TAKE offset ys ++ value::tail ++ DROP (offset + SUC (LENGTH tail)) ys -/
theorem byte_copy_update_suffix {α : Type} [Nonempty α] (offset : Nat) (ys : List α) (value : α) (tail : List α) :
    offset < LENGTH ys →
      APPEND (APPEND (TAKE (offset + 1) (LUPDATE value offset ys)) tail)
          (DROP (offset + 1 + LENGTH tail) (LUPDATE value offset ys)) =
        APPEND (APPEND (TAKE offset ys) (value :: tail)) (DROP (offset + Nat.succ (LENGTH tail)) ys) := by
  hol4 ⟨offset ys value tail⟩ (Induct
  \\ Cases_on ys
  \\ fs [LUPDATE_def])

/- HOL4: ∀be ts sp st dm flag p w vars array_flag target_base bytes refs offset ys m a.
    good_dimindex (:α) ∧ memory_rel c be ts refs sp st m dm ((RefPtr flag p,Word w)::vars) ∧ lookup p refs = SOME (ByteArray array_flag ys) ∧
    get_real_addr c st w = SOME target_base ∧ offset + LENGTH bytes ≤ LENGTH ys ∧
    byte_copy_range_inv (LENGTH bytes) a (target_base + bytes_in_word + n2w offset) m dm ∧
    (∀i. i < LENGTH bytes ⇒ mem_load_byte_aux m dm be (a + n2w i) = SOME bytes❲i❳) ⇒
    ∃final.
      byte_copy_seq be (LENGTH bytes) a (target_base + bytes_in_word + n2w offset) m dm = SOME final ∧
      memory_rel c be ts (insert p (ByteArray array_flag (TAKE offset ys ++ bytes ++ DROP (offset + LENGTH bytes) ys)) refs) sp st final dm
        ((RefPtr flag p,Word w)::vars) -/
theorem byte_copy_seq_memory_rel {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (flag : Prop) (p : Nat) (w : word α) (vars : List (v × word_loc α)) (array_flag : Prop) (target_base : word α) (bytes : List (word (Fin 8))) (refs : spt (ref v)) (offset : Nat) (ys : List (word (Fin 8))) (m : word α → word_loc α) (a : word α) :
    (good_dimindex α ∧
        memory_rel c be ts refs sp st m dm ((v.RefPtr flag p, Word w) :: vars) ∧
          lookup p refs = some (bvlSem.ByteArray array_flag ys) ∧
            get_real_addr c st w = some target_base ∧
              offset + LENGTH bytes ≤ LENGTH ys ∧
                byte_copy_range_inv (LENGTH bytes) a (word_add (word_add target_base bytes_in_word) (n2w offset)) m dm ∧
                  ∀ (i : Nat), i < LENGTH bytes → mem_load_byte_aux m dm be (word_add a (n2w i)) = some (EL i bytes)) →
      ∃ final,
        byte_copy_seq be (LENGTH bytes) a (word_add (word_add target_base bytes_in_word) (n2w offset)) m dm = some final ∧
          memory_rel c be ts
            (sptree.insert p
              (bvlSem.ByteArray array_flag (APPEND (APPEND (TAKE offset ys) bytes) (DROP (offset + LENGTH bytes) ys)))
              refs)
            sp st final dm ((v.RefPtr flag p, Word w) :: vars) := by
  replayed

/- HOL4: ∀n args c k prefix_bytes a b ret_val l1 l2 s model final smx.
    good_dimindex (:α) ∧ dimindex (:α) = arch_width_bits c.arch_width ∧ k = dimindex (:α) DIV 8 ∧ (c.be ⇔ s.be) ∧
    n < dimword (:α) ∧ byte_copy_align_inv k n prefix_bytes a b s.memory model s.mdomain ∧
    (∃md. lookup ByteCopyAlign_location s.code = SOME (5,ByteCopyAlign_code c,md)) ∧
    (∃md. lookup ByteCopyLoop_location s.code = SOME (8,ByteCopyLoop_code c,md)) ∧
    (∃md. lookup ByteCopyAdd_location s.code = SOME (5,ByteCopyAdd_code,md)) ∧ option_le s.stack_max smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAlign_location s.stack_size)) smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyLoop_location s.stack_size)) smx ∧
    option_le (OPTION_MAP2 $+ (stack_size s.stack) (lookup ByteCopyAdd_location s.stack_size)) smx ∧ n + 3 ≤ s.clock ∧
    get_vars args s = SOME [Loc l1 l2; Word (n2w n); Word a; Word b; ret_val] ∧
    word_copy_fwd s.be (n2w n) a b model s.mdomain = SOME final ⇒
    ∃remaining_clock used_stack.
      remaining_clock ≤ s.clock ∧ option_le used_stack smx ∧
      evaluate (Call NONE (SOME ByteCopyAlign_location) args NONE,s) =
      (SOME (Result (Loc l1 l2) [ret_val]),
       s with
       <|clock := remaining_clock; memory := final; locals := LN; locals_size := SOME 0; stack_max := used_stack|>) -/
theorem CopyByteAlign_call {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (args : List Nat) (c : config) (k : Nat) (prefix_bytes : Nat) (a : word α) (b : word α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (s : wordSem.state α β γ) (model : word α → word_loc α) (final : word α → word_loc α) (smx : Option Nat) :
    good_dimindex α ∧
        dimindex α = arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) ∧
          k = dimindex α / 8 ∧
            data_to_word.recordtype.config.seldef.be c = wordSem.state.be s ∧
              n < dimword α ∧
                byte_copy_align_inv k n prefix_bytes a b (wordSem.state.memory s) model (wordSem.state.mdomain s) ∧
                  (∃ md, lookup ByteCopyAlign_location (wordSem.state.code s) = some (5, ByteCopyAlign_code c, md)) ∧
                    (∃ md, lookup ByteCopyLoop_location (wordSem.state.code s) = some (8, ByteCopyLoop_code c, md)) ∧
                      (∃ md, lookup ByteCopyAdd_location (wordSem.state.code s) = some (5, ByteCopyAdd_code, md)) ∧
                        option_le (wordSem.state.stack_max s) smx ∧
                          option_le
                              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                (lookup ByteCopyAlign_location (wordSem.state.stack_size s)))
                              smx ∧
                            option_le
                                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                  (lookup ByteCopyLoop_location (wordSem.state.stack_size s)))
                                smx ∧
                              option_le
                                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                                    (lookup ByteCopyAdd_location (wordSem.state.stack_size s)))
                                  smx ∧
                                n + 3 ≤ wordSem.state.clock s ∧
                                  wordSem.get_vars args s = some [Loc l1 l2, Word (n2w n), Word a, Word b, ret_val] ∧
                                    word_copy_fwd (wordSem.state.be s) (n2w n) a b model (wordSem.state.mdomain s) =
                                      some final →
      ∃ remaining_clock used_stack,
        remaining_clock ≤ wordSem.state.clock s ∧
          option_le used_stack smx ∧
            evaluate (Call none (some ByteCopyAlign_location) args none, s) =
              (some (Result (Loc l1 l2) [ret_val]),
                { s with
                  locals := LN, locals_size := some 0, stack_max := used_stack, memory := final,
                  clock := remaining_clock }) := by
  replayed

/- HOL4: (push_env x y s).store = s.store ∧ (push_env x y s).memory = s.memory ∧ (push_env x y s).mdomain = s.mdomain ∧
  (push_env x y s).code = s.code ∧ ((push_env x y s).be ⇔ s.be) -/
theorem push_env_store {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x : spt (word_loc α) × spt (word_loc α)) (y : Option (Nat × prog × Nat × Nat)) (s : wordSem.state α β γ) :
    wordSem.state.store (push_env x y s) = wordSem.state.store s ∧
      wordSem.state.memory (push_env x y s) = wordSem.state.memory s ∧
        wordSem.state.mdomain (push_env x y s) = wordSem.state.mdomain s ∧
          wordSem.state.code (push_env x y s) = wordSem.state.code s ∧
            wordSem.state.be (push_env x y s) = wordSem.state.be s := by
  hol4 ⟨⟩ (Cases_on y
  \\ fs [wordSem.push_env_def]
  \\ TRY pairarg_tac
  \\ fs []
  \\ PairCases_on x'
  \\ fs [wordSem.push_env_def]
  \\ TRY pairarg_tac
  \\ fs [])

/- HOL4: ¬(i < 0) ⇔ ∃n. i = &n -/
theorem not_less_zero_int_eq (i : Int) : (¬i < int_of_num 0) = ∃ n, i = int_of_num n := by
  hol4 ⟨⟩ (Cases_on i
  \\ fs [])
hol4_add_simps «arch_width_eq32» «arch_bytes_scaled_word»

/- HOL4: cut_env kept_names s_locals = SOME x ∧ cut_envs (adjust_sets kept_names) t_locals = SOME (y1,y2) ∧ n ∈ domain x ⇒
  adjust_var n ∈ domain y2 -/
theorem IN_adjust_var_lemma {α β : Type} [Nonempty α] [Nonempty β] (kept_names : spt Unit) (s_locals : spt α) (x : spt α) (t_locals : spt β) (y1 : spt β) (y2 : spt β) (n : Nat) :
    dataSem.cut_env kept_names s_locals = some x ∧
        cut_envs (adjust_sets kept_names) t_locals = some (y1, y2) ∧ IN n (domain x) →
      IN (adjust_var n) (domain y2) := by
  hol4 ⟨⟩ (rw_ []
  \\ gvs [wordSem.cut_envs_def, AllCaseEqs, adjust_sets_def, wordSem.cut_names_def, lookup_inter_alt, dataSem.cut_env_def]
  \\ gvs [domain_union, domain_inter, adjust_var_IN_adjust_set]
  \\ gvs [SUBSET_DEF]
  \\ first_x_assum irule
  \\ simp_ [adjust_var_IN_adjust_set])

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (&n) ⇒ Smallnum (&n) ⋙ 1 = n2w n -/
theorem Smallnum_lsr_1 {α : Type} [Nonempty α] (n : Nat) :
    good_dimindex α ∧ small_int (dimindex α) (int_of_num n) → (word_lsr (Smallnum (int_of_num n)) 1 : word α) = n2w n := by
  replayed

/- HOL4: (∃neq. op = MemOp (ScanByte neq)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ScanByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ neq, op = MemOp (ScanByte neq)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: ∀s b a n fast slow.
    get_var 3 s = SOME (Word (b − a)) ∧ get_var 5 s = SOME (Word (a − b)) ∧ get_var 6 s = SOME (Word n) ⇒
    evaluate (If NotLower 3 (Reg 6) (If NotLower 5 (Reg 6) fast slow) slow,s) = if n ≤₊ b − a ∧ n ≤₊ a − b then evaluate (fast,s) else evaluate (slow,s) -/
theorem evaluate_ByteCopyDispatch {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (s : wordSem.state α β γ) (b : word α) (a : word α) (n : word α) (fast : prog) (slow : prog) :
    get_var 3 s = some (Word (word_sub b a)) ∧ get_var 5 s = some (Word (word_sub a b)) ∧ get_var 6 s = some (Word n) →
      evaluate (If NotLower 3 (Reg 6) (If NotLower 5 (Reg 6) fast slow) slow, s) =
        if word_ls n (word_sub b a) ∧ word_ls n (word_sub a b) then evaluate (fast, s) else evaluate (slow, s) := by
  replayed

/- HOL4: do_app_aux (MemOp (CopyWord F)) vs s = Rval (v,s2) ⇔
  ∃copy_source copy_source_values copy_source_offset copy_length copy_target_flag copy_target_location copy_target_values copy_target_offset copy_result_values.
    vs = [copy_source; Number copy_source_offset; Number copy_length; RefPtr copy_target_flag copy_target_location; Number copy_target_offset] ∧
    word_copy_source s.refs copy_source copy_source_values ∧ lookup copy_target_location s.refs = SOME (ValueArray copy_target_values) ∧
    copy_array (copy_source_values,copy_source_offset) copy_length (SOME (copy_target_values,copy_target_offset)) = SOME copy_result_values ∧ v = Unit ∧
    s2 = s with refs := insert copy_target_location (ValueArray copy_result_values) s.refs -/
theorem do_app_aux_CopyWord_F {β α : Type} [Nonempty β] [Nonempty α] (vs : List v) (s : dataSem.state α β) (v : dataSem.v) (s2 : dataSem.state α β) :
    (do_app_aux (MemOp (CopyWord False)) vs s = Rval (v, s2)) =
      ∃ copy_source copy_source_values copy_source_offset copy_length copy_target_flag copy_target_location
        copy_target_values copy_target_offset copy_result_values,
        vs =
            [copy_source, dataSem.v.Number copy_source_offset, dataSem.v.Number copy_length,
              dataSem.v.RefPtr copy_target_flag copy_target_location, dataSem.v.Number copy_target_offset] ∧
          word_copy_source (dataSem.state.refs s) copy_source copy_source_values ∧
            lookup copy_target_location (dataSem.state.refs s) = some (ValueArray copy_target_values) ∧
              copy_array (copy_source_values, copy_source_offset) copy_length
                    (some (copy_target_values, copy_target_offset)) =
                  some copy_result_values ∧
                v = dataSem.Unit ∧
                  s2 =
                    { s with
                      refs := sptree.insert copy_target_location (ValueArray copy_result_values) (dataSem.state.refs s) } := by
  hol4 ⟨⟩ (simp_ [do_app_aux_def, AllCaseEqs, word_copy_source_def, PULL_EXISTS]
  \\ eq_tac
  \\ rw_ []
  \\ gvs [])

/- HOL4: do_app_aux (MemOp (CopyWord T)) vs s = Rval (v,s2) ⇔
  ∃copy_source copy_source_values copy_source_offset copy_length copy_result_values.
    vs = [copy_source; Number copy_source_offset; Number copy_length] ∧ word_copy_source s.refs copy_source copy_source_values ∧
    copy_array (copy_source_values,copy_source_offset) copy_length NONE = SOME copy_result_values ∧
    (copy_result_values = [] ∧ v = Block 0 0 [] ∧ s2 = s ∨
     copy_result_values ≠ [] ∧ with_fresh_ts s 1 (λts next. Rval (Block ts 0 copy_result_values,next)) = Rval (v,s2)) -/
theorem do_app_aux_CopyWord_T {β α : Type} [Nonempty β] [Nonempty α] (vs : List v) (s : dataSem.state α β) (v : dataSem.v) (s2 : dataSem.state α β) :
    (do_app_aux (MemOp (CopyWord True)) vs s = Rval (v, s2)) =
      ∃ copy_source copy_source_values copy_source_offset copy_length copy_result_values,
        vs = [copy_source, dataSem.v.Number copy_source_offset, dataSem.v.Number copy_length] ∧
          word_copy_source (dataSem.state.refs s) copy_source copy_source_values ∧
            copy_array (copy_source_values, copy_source_offset) copy_length none = some copy_result_values ∧
              (copy_result_values = [] ∧ v = dataSem.v.Block 0 0 [] ∧ s2 = s ∨
                ¬copy_result_values = [] ∧
                  (with_fresh_ts s 1 fun ts next => Rval (dataSem.v.Block ts 0 copy_result_values, next) :
                      semanticPrimitives.result (dataSem.v × dataSem.state α β) dataSem.v) =
                    Rval (v, s2)) := by
  hol4 ⟨⟩ (simp_ [do_app_aux_def, AllCaseEqs, word_copy_source_def, PULL_EXISTS]
  \\ eq_tac
  \\ rw_ []
  \\ gvs [])

/- HOL4: op = MemOp (CopyWord F) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_CopyWord {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp (CopyWord False) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size ≠ 0 ∧ c.len_size + 9 < dimindex (:α) ⇒
  3w ‖ n2w (2 * copy_count) ≪ (arch_width_bits c.arch_width − c.len_size − 1) = n2w (make_header c 0 copy_count) -/
theorem copy_word_header {α : Type} [Nonempty α] (c : config) (copy_count : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
          data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α →
      (word_or (n2w 3)
            (word_lsl (n2w ((2 : Nat) * copy_count))
              (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                  data_to_word.recordtype.config.seldef.len_size c -
                (1 : Nat))) :
          word α) =
        n2w (make_header c 0 copy_count) := by
  replayed

/- HOL4: op = MemOp (CopyWord T) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_CopyWord_new {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp (CopyWord True) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃new_flag. op = MemOp (CopyByte new_flag) ∧ ¬new_flag) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_CopyByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ new_flag, op = MemOp (CopyByte new_flag) ∧ ¬new_flag) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: ∀k n prefix_bytes a b model dm actual.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_copy_range_inv n a b model dm ∧ byte_copy_memory_rel k ((n − prefix_bytes) DIV (3 * k)) b actual model ⇒
    ∀i. i < n ⇒ actual (byte_align (a + n2w i)) = model (byte_align (a + n2w i)) -/
theorem byte_copy_alloc_source {α : Type} [Nonempty α] (k : Nat) (n : Nat) (prefix_bytes : Nat) (a : word α) (b : word α) (model : word α → word_loc α) (dm : word α → Prop) (actual : word α → word_loc α) :
    good_dimindex α ∧
        k = dimindex α / 8 ∧
          byte_copy_range_inv n a b model dm ∧ byte_copy_memory_rel k ((n - prefix_bytes) / (3 * k)) b actual model →
      ∀ (i : Nat), i < n → actual (byte_align (word_add a (n2w i))) = model (byte_align (word_add a (n2w i))) := by
  replayed

/- HOL4: ∀k prefix_bytes j n. 0 < k ∧ prefix_bytes < k ∧ j + 4 < n DIV k + 1 ⇒ j < 3 * ((n − prefix_bytes) DIV (3 * k)) -/
theorem byte_copy_alloc_middle (k : Nat) (prefix_bytes : Nat) (j : Nat) (n : Nat) :
    0 < k ∧ prefix_bytes < k ∧ j + 4 < n / k + 1 → j < 3 * ((n - prefix_bytes) / (3 * k)) := by
  replayed

/- HOL4: ∀k prefix_bytes payload_words n b original dm model actual.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ prefix_bytes < k ∧ payload_words = n DIV k + 1 ∧
    store_list b (REPLICATE payload_words (Word 0w)) original dm = SOME model ∧
    (∀p. (∃j. j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4) ∧ p = b + n2w (j * k)) ⇒ actual p = Word 0w) ∧
    (∀p. (∀j. j < payload_words ⇒ p ≠ b + n2w (j * k)) ⇒ actual p = original p) ⇒
    byte_copy_memory_rel k ((n − prefix_bytes) DIV (3 * k)) b actual model -/
theorem byte_copy_alloc_memory {α : Type} [Nonempty α] (k : Nat) (prefix_bytes : Nat) (payload_words : Nat) (n : Nat) (b : word α) (original : word α → word_loc α) (dm : word α → Prop) (model : word α → word_loc α) (actual : word α → word_loc α) :
    (good_dimindex α ∧
        k = dimindex α / 8 ∧
          prefix_bytes < k ∧
            payload_words = n / k + 1 ∧
              store_list b (REPLICATE payload_words (Word (n2w 0))) original dm = some model ∧
                (∀ (p : word α),
                    (∃ j, j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4) ∧ p = word_add b (n2w (j * k))) →
                      actual p = Word (n2w 0)) ∧
                  ∀ (p : word α),
                    (∀ (j : Nat), j < payload_words → ¬p = word_add b (n2w (j * k))) → actual p = original p) →
      byte_copy_memory_rel k ((n - prefix_bytes) / (3 * k)) b actual model := by
  replayed

/- HOL4: good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_aligned b ∧ byte_copy_range_inv n a b model dm ∧ actual b = model b ∧
  (∀prefix_bytes. prefix_bytes < k ⇒ byte_copy_memory_rel k ((n − prefix_bytes) DIV (3 * k)) b actual model) ⇒
  ∃prefix_bytes. byte_copy_align_inv k n prefix_bytes a b actual model dm -/
theorem byte_copy_alloc_align_initial {α : Type} [Nonempty α] (k : Nat) (b : word α) (n : Nat) (a : word α) (model : word α → word_loc α) (dm : word α → Prop) (actual : word α → word_loc α) :
    (good_dimindex α ∧
        k = dimindex α / 8 ∧
          byte_aligned b ∧
            byte_copy_range_inv n a b model dm ∧
              actual b = model b ∧
                ∀ (prefix_bytes : Nat),
                  prefix_bytes < k → byte_copy_memory_rel k ((n - prefix_bytes) / (3 * k)) b actual model) →
      ∃ prefix_bytes, byte_copy_align_inv k n prefix_bytes a b actual model dm := by
  replayed

/- HOL4: 0 < payload_words ⇒
  (j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4) ⇔
   j = 0 ∨ j = payload_words − 1 ∨ 2 ≤ payload_words ∧ j = payload_words − 2 ∨ 3 ≤ payload_words ∧ j = payload_words − 3 ∨
   4 ≤ payload_words ∧ j = payload_words − 4) -/
theorem byte_copy_alloc_edge_indices (payload_words : Nat) (j : Nat) :
    0 < payload_words →
      (j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4)) =
        (j = 0 ∨
          j = payload_words - 1 ∨
            2 ≤ payload_words ∧ j = payload_words - 2 ∨
              3 ≤ payload_words ∧ j = payload_words - 3 ∨ 4 ≤ payload_words ∧ j = payload_words - 4) := by
  hol4 ⟨⟩ (strip_tac
  \\ decide_tac)

/- HOL4: j < payload_words ⇒ base + n2w ((payload_words − 1) * k) − n2w (j * k) = base + n2w ((payload_words − (j + 1)) * k) -/
theorem byte_copy_alloc_init_address {α : Type} [Nonempty α] (j : Nat) (payload_words : Nat) (base : word α) (k : Nat) :
    j < payload_words →
      word_sub (word_add base (n2w ((payload_words - 1) * k))) (n2w (j * k)) =
        word_add base (n2w ((payload_words - (j + 1)) * k)) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (j ≤ payload_words - 1) by_ decide_tac
  \\ hol_have (j * k ≤ (payload_words - 1) * k) by_ simp_ [LE_MULT_RCANCEL]
  \\ hol_have (payload_words - 1 - j = payload_words - (j + 1)) by_ decide_tac
  \\ simp_ [WORD_ADD_SUB_ASSOC, GSYM n2w_sub, GSYM RIGHT_SUB_DISTRIB])

/- HOL4: 0 < payload_words ⇒
  ∀p. byte_copy_alloc_init k payload_words base m p = if ∃j. j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4) ∧ p = base + n2w (j * k) then Word 0w else m p -/
theorem byte_copy_alloc_init_apply {β α : Type} [Nonempty β] [Nonempty α] (payload_words : Nat) (k : Nat) (base : word α) (m : word α → word_loc β) :
    0 < payload_words →
      ∀ (p : word α),
        byte_copy_alloc_init k payload_words base m p =
          if ∃ j, j < payload_words ∧ (j = 0 ∨ payload_words ≤ j + 4) ∧ p = word_add base (n2w (j * k)) then Word (n2w 0)
          else m p := by
  replayed

/- HOL4: good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_aligned b ∧ payload_words = n DIV k + 1 ∧ byte_copy_range_inv n a b model dm ∧
  store_list b (REPLICATE payload_words (Word 0w)) original dm = SOME model ⇒
  ∃prefix_bytes. byte_copy_align_inv k n prefix_bytes a b (byte_copy_alloc_init k payload_words b original) model dm -/
theorem byte_copy_alloc_ready {α : Type} [Nonempty α] (k : Nat) (b : word α) (payload_words : Nat) (n : Nat) (a : word α) (model : word α → word_loc α) (dm : word α → Prop) (original : word α → word_loc α) :
    good_dimindex α ∧
        k = dimindex α / 8 ∧
          byte_aligned b ∧
            payload_words = n / k + 1 ∧
              byte_copy_range_inv n a b model dm ∧
                store_list b (REPLICATE payload_words (Word (n2w 0))) original dm = some model →
      ∃ prefix_bytes, byte_copy_align_inv k n prefix_bytes a b (byte_copy_alloc_init k payload_words b original) model dm := by
  replayed

/- HOL4: do_app (MemOp (CopyByte T)) vals s = Rval (v,s') ⇒ ∃flag src offset len. vals = [RefPtr flag src; Number offset; Number len] -/
theorem do_app_CopyByte_new_shape {β α : Type} [Nonempty β] [Nonempty α] (vals : List v) (s : dataSem.state α β) (v : dataSem.v) (s' : dataSem.state α β) :
    do_app (MemOp (CopyByte True)) vals s = Rval (v, s') →
      ∃ flag src offset len, vals = [dataSem.v.RefPtr flag src, dataSem.v.Number offset, dataSem.v.Number len] := by
  replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr flag1 p1,Word w1)::(RefPtr flag2 p2,Word w2)::vars) ∧ lookup p1 refs = SOME (ByteArray array_flag1 xs) ∧
  lookup p2 refs = SOME (ByteArray array_flag2 ys) ∧ good_dimindex (:α) ∧ p1 ≠ p2 ∧ get_real_addr c st w1 = SOME a ∧ get_real_addr c st w2 = SOME b ∧
  offset + n ≤ LENGTH xs ∧ n ≤ LENGTH ys ⇒
  byte_copy_range_inv n (a + bytes_in_word + n2w offset) (b + bytes_in_word) m dm -/
theorem byte_copy_range_inv_from_arrays {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (flag1 : Prop) (p1 : Nat) (w1 : word α) (flag2 : Prop) (p2 : Nat) (w2 : word α) (vars : List (v × word_loc α)) (array_flag1 : Prop) (xs : List (word (Fin 8))) (array_flag2 : Prop) (ys : List (word (Fin 8))) (a : word α) (b : word α) (offset : Nat) (n : Nat) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr flag1 p1, Word w1) :: (v.RefPtr flag2 p2, Word w2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray array_flag1 xs) ∧
          lookup p2 refs = some (bvlSem.ByteArray array_flag2 ys) ∧
            good_dimindex α ∧
              ¬p1 = p2 ∧
                get_real_addr c st w1 = some a ∧ get_real_addr c st w2 = some b ∧ offset + n ≤ LENGTH xs ∧ n ≤ LENGTH ys →
      byte_copy_range_inv n (word_add (word_add a bytes_in_word) (n2w offset)) (word_add b bytes_in_word) m dm := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (∀ i, i < LENGTH xs → mem_load_byte_aux m dm be (a + bytes_in_word + n2w i) = some (EL i xs)) by_ (rpt strip_tac
   \\ (drule_all memory_rel_ByteArray_loads \\ disch_then irule))
  \\ hol_have (∀ i j, i < LENGTH xs ∧ j < LENGTH ys → a + bytes_in_word + n2w i ≠ b + bytes_in_word + n2w j) by_ ((qx_gen_tac i \\ qx_gen_tac j)
   \\ strip_tac
   \\ (drule_all memory_rel_byte_arrays_disjoint \\ disch_then irule))
  \\ qpat_x_assum (memory_rel _ _ _ _ _ _ _ _ _) (then_into memory_rel_swap assume_tac)
  \\ hol_have (∀ i, i < LENGTH ys → mem_load_byte_aux m dm be (b + bytes_in_word + n2w i) = some (EL i ys)) by_ (rpt strip_tac
   \\ (drule_all memory_rel_ByteArray_loads \\ disch_then irule))
  \\ rewrite_tac [byte_copy_range_inv_def, address.word_arith_lemma1]
  \\ conj_tac
  >- (qx_gen_tac i
   \\ strip_tac
   \\ qpat_x_assum (∀ i, i < LENGTH xs → _) (qspecl_then [offset + i] mp_tac)
   \\ impl_tac
   >- decide_tac
   \\ strip_tac
   \\ qpat_x_assum (∀ i, i < LENGTH ys → _) (qspecl_then [i] mp_tac)
   \\ impl_tac
   >- decide_tac
   \\ strip_tac
   \\ gvs [wordSem.mem_load_byte_aux_def, wordSem.isWord_def, AllCaseEqs])
  \\ (qx_gen_tac i \\ qx_gen_tac j)
  \\ strip_tac
  \\ qpat_x_assum (∀ i j, i < LENGTH xs ∧ j < LENGTH ys → _) (qspecl_then [offset + i, j] mp_tac)
  \\ impl_tac
  >- decide_tac
  \\ simp_ [])

/- HOL4: get_var count_reg s = SOME (Word (n2w len)) ∧ get_var zero_reg s = SOME (Word 0w) ∧ word_exp s address_exp = SOME (Word p) ∧ len < dimword (:α) ∧
  limit < dimword (:α) ∧ (¬(len < limit) ⇒ p ∈ s.mdomain) ⇒
  evaluate (If Lower count_reg (Imm (&limit)) Skip (Store address_exp zero_reg),s) =
  (NONE,s with memory := if len < limit then s.memory else s.memory⦇p ↦ Word 0w⦈) -/
theorem evaluate_byte_copy_clear {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (count_reg : Nat) (s : wordSem.state α γ ffi) (len : Nat) (zero_reg : Nat) (address_exp : exp) (p : word α) (limit : Nat) :
    get_var count_reg s = some (Word (n2w len)) ∧
        get_var zero_reg s = some (Word (n2w 0)) ∧
          word_exp s address_exp = some (Word p) ∧
            len < dimword α ∧ limit < dimword α ∧ (¬len < limit → IN p (wordSem.state.mdomain s)) →
      evaluate (If Lower count_reg (Imm (int_of_num limit)) Skip (Store address_exp zero_reg), s) =
        (none,
          { s with
            memory := if len < limit then wordSem.state.memory s else UPDATE p (Word (n2w 0)) (wordSem.state.memory s) }) := by
  replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ⇒
  7w ‖ (bytes_in_word + n2w len) ≪ (dimindex (:α) − shift (dimindex (:α)) − c.len_size) = n2w (make_byte_header c T len) -/
theorem byte_copy_alloc_header {α : Type} [Nonempty α] (c : config) (len : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α →
      (word_or (n2w 7)
            (word_lsl (word_add bytes_in_word (n2w len))
              (dimindex α - word_shift (dimindex α) - data_to_word.recordtype.config.seldef.len_size c)) :
          word α) =
        n2w (make_byte_header c True len) := by
  replayed

/- HOL4: ∀c len k payload_words s base.
    good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧
    len < dimword (:α) DIV 8 ∧ k = dimindex (:α) DIV 8 ∧ payload_words = byte_len (dimindex (:α)) len ∧
    get_var 6 s = SOME (Word (n2w (2 * len))) ∧ FLOOKUP s.store NextFree = SOME (Word base) ∧
    (∀j. j ≤ payload_words ⇒ base + n2w j * bytes_in_word ∈ s.mdomain) ⇒
    ∃locals.
      evaluate (ByteCopyNewInit_code c,s) =
      (NONE,
       s with
       <|locals := locals;
         memory :=
           byte_copy_alloc_init k payload_words (base + bytes_in_word)
             s.memory⦇base ↦ Word (n2w (make_byte_header c T len))⦈;
         store := s.store⟨NextFree ↦ Word (base + bytes_in_word * n2w (payload_words + 1))⟩|>) ∧
      lookup 9 locals = SOME (Word base) ∧ ∀v. v < 9 ∧ EVEN v ⇒ lookup v locals = lookup v s.locals -/
theorem evaluate_ByteCopyNewInit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (len : Nat) (k : Nat) (payload_words : Nat) (s : wordSem.state α γ ffi) (base : word α) :
    (good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
            len < dimword α / 8 ∧
              k = dimindex α / 8 ∧
                payload_words = byte_len (dimindex α) len ∧
                  get_var 6 s = some (Word (n2w (2 * len))) ∧
                    FLOOKUP (wordSem.state.store s) NextFree = some (Word base) ∧
                      ∀ (j : Nat),
                        j ≤ payload_words →
                          IN (word_add base (word_mul (n2w j) bytes_in_word)) (wordSem.state.mdomain s)) →
      ∃ locals,
        evaluate (ByteCopyNewInit_code c, s) =
            (none,
              { s with
                locals := locals,
                store :=
                  FUPDATE (wordSem.state.store s)
                    (NextFree, Word (word_add base (word_mul bytes_in_word (n2w (payload_words + 1))))),
                memory :=
                  byte_copy_alloc_init k payload_words (word_add base bytes_in_word)
                    (UPDATE base (Word (n2w (make_byte_header c True len))) (wordSem.state.memory s)) }) ∧
          lookup 9 locals = some (Word base) ∧
            ∀ (v : Nat), v < 9 ∧ EVEN v → lookup v locals = lookup v (wordSem.state.locals s) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars [0; 1; 2] s.locals = SOME vals ∧ t.clock = MustTerminate_limit (:α) − 1 ∧
  pop_env s = SOME s1 ∧ is_env (HD s.stack) ∧ s.locals_size = lookup ByteCopyNew_location s.stack_frame_sizes ∧
  do_app (MemOp (CopyByte T)) vals s1 = Rval (v,s2) ⇒
  ∃q r new_clock.
    evaluate (ByteCopyNew_code c,t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒
     ∃rv.
       q = SOME (Result (Loc l1 l2) [rv]) ∧
       state_rel c r1 r2 (s2 with <|locals := LN; locals_size := SOME 0; clock := new_clock; stack := s.stack|>) r
         (SOME [(v,rv)]) locs) -/
theorem CopyByteNew_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (vals : List v) (s1 : dataSem.state γ ffi) (v : dataSem.v) (s2 : dataSem.state γ ffi) (r1 : Nat) (r2 : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars [0, 1, 2] (dataSem.state.locals s) = some vals ∧
          wordSem.state.clock t = MustTerminate_limit α - 1 ∧
            pop_env s = some s1 ∧
              is_env (HD (dataSem.state.stack s)) ∧
                dataSem.state.locals_size s = lookup ByteCopyNew_location (dataSem.state.stack_frame_sizes s) ∧
                  do_app (MemOp (CopyByte True)) vals s1 = Rval (v, s2) →
      ∃ q r new_clock,
        evaluate (ByteCopyNew_code c, t) = (q, r) ∧
          (q = some NotEnoughSpace →
              wordSem.state.ffi r = wordSem.state.ffi t ∧
                option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
            (¬q = some NotEnoughSpace →
              ∃ rv,
                q = some (Result (Loc l1 l2) [rv]) ∧
                  state_rel c r1 r2
                    { s2 with locals := LN, locals_size := some 0, stack := dataSem.state.stack s, clock := new_clock } r
                    (some [(v, rv)]) locs) := by
  replayed

/- HOL4: do_app (MemOp (CopyByte T)) vals s = Rval (v,s2) ⇒
  s2.stack_max =
  OPTION_MAP2 MAX s.stack_max
    (OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits (MemOp (CopyByte T)) vals) (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)) ∧
  do_app (MemOp (CopyByte T)) vals (s with stack_max := s2.stack_max) = Rval (v,s2) -/
theorem do_app_CopyByte_new_stack {β α : Type} [Nonempty β] [Nonempty α] (vals : List v) (s : dataSem.state α β) (v : dataSem.v) (s2 : dataSem.state α β) :
    do_app (MemOp (CopyByte True)) vals s = Rval (v, s2) →
      dataSem.state.stack_max s2 =
          OPTION_MAP2 MAX (dataSem.state.stack_max s)
            (OPTION_MAP2 HAdd.hAdd
              (stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) (MemOp (CopyByte True)) vals)
              (OPTION_MAP2 HAdd.hAdd (size_of_stack (dataSem.state.stack s)) (dataSem.state.locals_size s))) ∧
        do_app (MemOp (CopyByte True)) vals { s with stack_max := dataSem.state.stack_max s2 } = Rval (v, s2) := by
  replayed

/- HOL4: state_rel c l1 l2 s t result locs ∧ option_le s.stack_max bound ⇒ state_rel c l1 l2 (s with <|stack_max := bound; safe_for_space := safe|>) t result locs -/
theorem state_rel_bound_stack_max {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (result : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) (bound : Option Nat) (safe : Prop) :
    state_rel c l1 l2 s t result locs ∧ option_le (dataSem.state.stack_max s) bound →
      state_rel c l1 l2 { s with stack_max := bound, safe_for_space := safe } t result locs := by
  replayed

/- HOL4: call_env args b (push_env (y1,y2) NONE (dec_clock (t with <|clock := ck'; termdep := tp|>))) =
  call_env args b (push_env (y1,y2) NONE t) with <|clock := ck' − 1; termdep := tp|> -/
theorem call_env_push_env_dec_clock_lift {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (args : List (word_loc α)) (b : Option Nat) (y1 : spt (word_loc α)) (y2 : spt (word_loc α)) (ck' : Nat) (tp : Nat) (t : wordSem.state α γ ffi) :
    call_env args b (push_env (y1, y2) none (dec_clock { t with clock := ck', termdep := tp })) =
      { call_env args b (push_env (y1, y2) none t) with clock := ck' - 1, termdep := tp } := by
  hol4 ⟨⟩ (simp_ [wordSem.dec_clock_def, wordSem.call_env_def, wordSem.push_env_def]
  \\ pairarg_tac
  \\ fs []
  \\ simp_ [wordSem.state_component_equality])

/- HOL4: op = MemOp (CopyByte T) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_CopyByte_new {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp (CopyByte True) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: ∀a1 a2 r1 r2 len be ck dm m l1 l2 t1 x1 x2.
    word_str_cmp_loop a1 a2 r1 r2 len dm m be ck = SOME (x1,x2) ∧ t1.memory = m ∧ t1.mdomain = dm ∧ (be ⇔ t1.be) ∧
    ck < t1.clock ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    (∃md. lookup StringCmpLoop_location t1.code = SOME (6,StringCmpLoop_code c,md)) ∧ get_var 0 t1 = SOME (Loc l1 l2) ∧
    get_var 2 t1 = SOME (Word a1) ∧ get_var 4 t1 = SOME (Word a2) ∧ get_var 6 t1 = SOME (Word len) ∧
    get_var 8 t1 = SOME (Word r1) ∧ get_var 10 t1 = SOME (Word r2) ⇒
    ∃ck max_stack.
      evaluate (StringCmpLoop_code c,t1) =
      (SOME (Result (Loc l1 l2) [Word x1; Word x2]),
       t1 with <|clock := ck; stack_max := max_stack; locals := LN; locals_size := SOME 0|>) ∧
      (max_stack ≠ t1.stack_max ⇒
       max_stack =
       OPTION_MAP2 MAX t1.stack_max (OPTION_MAP2 $+ (stack_size t1.stack) (lookup StringCmpLoop_location t1.stack_size))) -/
theorem evaluate_StringCmpLoop {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (a1 : word α) (a2 : word α) (r1 : word α) (r2 : word α) (len : word α) (be : Prop) (ck : Nat) (dm : word α → Prop) (m : word α → word_loc α) (l1 : Nat) (l2 : Nat) (t1 : wordSem.state α γ ffi) (x1 : word α) (x2 : word α) :
    word_str_cmp_loop a1 a2 r1 r2 len dm m be ck = some (x1, x2) ∧
        wordSem.state.memory t1 = m ∧
          wordSem.state.mdomain t1 = dm ∧
            be = wordSem.state.be t1 ∧
              ck < wordSem.state.clock t1 ∧
                good_dimindex α ∧
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                    (∃ md, lookup StringCmpLoop_location (wordSem.state.code t1) = some (6, StringCmpLoop_code c, md)) ∧
                      get_var 0 t1 = some (Loc l1 l2) ∧
                        get_var 2 t1 = some (Word a1) ∧
                          get_var 4 t1 = some (Word a2) ∧
                            get_var 6 t1 = some (Word len) ∧
                              get_var 8 t1 = some (Word r1) ∧ get_var 10 t1 = some (Word r2) →
      ∃ ck max_stack,
        evaluate (StringCmpLoop_code c, t1) =
            (some (Result (Loc l1 l2) [Word x1, Word x2]),
              { t1 with locals := LN, locals_size := some 0, stack_max := max_stack, clock := ck }) ∧
          (¬max_stack = wordSem.state.stack_max t1 →
            max_stack =
              OPTION_MAP2 MAX (wordSem.state.stack_max t1)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t1))
                  (lookup StringCmpLoop_location (wordSem.state.stack_size t1)))) := by
  replayed

/- HOL4: evaluate (AssignCmp dest cmp v1 v2,s) =
  case (get_var v1 s,get_var v2 s) of
    (NONE,v5) => evaluate (AssignCmp dest cmp v1 v2,s)
  | (SOME (Word x1),NONE) => evaluate (AssignCmp dest cmp v1 v2,s)
  | (SOME (Word x1),SOME (Word x2)) =>
    (NONE,set_var dest (if num_cmp cmp (w2n x1) (w2n x2) then Word 2w else Word 0w) s)
  | (SOME (Word x1),SOME (Loc v20 v21)) => evaluate (AssignCmp dest cmp v1 v2,s)
  | (SOME (Loc v12 v13),v5) => evaluate (AssignCmp dest cmp v1 v2,s) -/
theorem evaluate_AssignCmp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (dest : Nat) (cmp : opb) (v1 : Nat) (v2 : Nat) (s : wordSem.state α β γ) :
    evaluate (AssignCmp dest cmp v1 v2, s) =
      match (get_var v1 s, get_var v2 s) with
      | (v4, v5) =>
        match v4 with
        | none => evaluate (AssignCmp dest cmp v1 v2, s)
        | some v7 =>
          match v7 with
          | .Word x1 =>
            (match v5 with
            | none => evaluate (AssignCmp dest cmp v1 v2, s)
            | some v15 =>
              match v15 with
              | .Word x2 =>
                (none,
                  wordSem.set_var dest
                    (if semanticPrimitives.num_cmp cmp (w2n x1) (w2n x2) then Word (n2w 2) else Word (n2w 0)) s)
              | .Loc _ _ => evaluate (AssignCmp dest cmp v1 v2, s))
          | .Loc _ _ => evaluate (AssignCmp dest cmp v1 v2, s) := by
  replayed_by_kernel

/- HOL4: evaluate (Seq (Assign 9 (Var 5)) (Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),t1 with locals := l) =
  case (lookup 5 l,lookup 7 l) of
    (NONE,v3) => evaluate (Seq (Assign 9 (Var 5)) (Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),t1 with locals := l)
  | (SOME (Word w1),NONE) => evaluate (Seq (Assign 9 (Var 5)) (Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),t1 with locals := l)
  | (SOME (Word w1),SOME (Word w2)) => evaluate (p,t1 with locals := insert 9 (Word (n2w (MIN (w2n w1) (w2n w2)))) l)
  | (SOME (Word w1),SOME (Loc v18 v19)) => evaluate (Seq (Assign 9 (Var 5)) (Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),t1 with locals := l)
  | (SOME (Loc v10 v11),v3) => evaluate (Seq (Assign 9 (Var 5)) (Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),t1 with locals := l) -/
theorem evaluate_StringCmpMin {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (p : prog) (l : spt (word_loc α)) (t1 : wordSem.state α β γ) :
    evaluate
        (wordLang.Seq (Assign 9 (Var 5)) (wordLang.Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),
          { t1 with locals := l }) =
      match (lookup 5 l, lookup 7 l) with
      | (v2, v3) =>
        match v2 with
        | none =>
          evaluate
            (wordLang.Seq (Assign 9 (Var 5)) (wordLang.Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),
              { t1 with locals := l })
        | some v5 =>
          match v5 with
          | .Word w1 =>
            (match v3 with
            | none =>
              evaluate
                (wordLang.Seq (Assign 9 (Var 5)) (wordLang.Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),
                  { t1 with locals := l })
            | some v13 =>
              match v13 with
              | .Word w2 => evaluate (p, { t1 with locals := sptree.insert 9 (Word (n2w (MIN (w2n w1) (w2n w2)))) l })
              | .Loc _ _ =>
                evaluate
                  (wordLang.Seq (Assign 9 (Var 5)) (wordLang.Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),
                    { t1 with locals := l }))
          | .Loc _ _ =>
            evaluate
              (wordLang.Seq (Assign 9 (Var 5)) (wordLang.Seq (If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip) p),
                { t1 with locals := l }) := by
  replayed_by_kernel

/- HOL4: (∃b cmp. op = MemOp (StringCmp b cmp)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_StringCmp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ b cmp, op = MemOp (StringCmp b cmp)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: ∀a1 a2 l dm m l1 l2 t1 m1.
    word_xor_bytes a1 a2 l dm m = SOME m1 ∧ t1.memory = m ∧ t1.mdomain = dm ∧ w2n l < t1.clock ∧ good_dimindex (:α) ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ (∃md. lookup XorLoop_location t1.code = SOME (4,XorLoop_code c,md)) ∧
    get_var 0 t1 = SOME (Loc l1 l2) ∧ get_var 2 t1 = SOME (Word a2) ∧ get_var 4 t1 = SOME (Word a1) ∧
    get_var 6 t1 = SOME (Word l) ⇒
    ∃ck max_stack.
      evaluate (XorLoop_code c,t1) =
      (SOME (Result (Loc l1 l2) [Word 0w]),
       t1 with <|memory := m1; clock := ck; stack_max := max_stack; locals := LN; locals_size := SOME 0|>) ∧
      (max_stack ≠ t1.stack_max ⇒
       max_stack =
       OPTION_MAP2 MAX t1.stack_max (OPTION_MAP2 $+ (stack_size t1.stack) (lookup XorLoop_location t1.stack_size))) -/
theorem evaluate_XorLoop {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (a1 : word α) (a2 : word α) (l : word α) (dm : word α → Prop) (m : word α → word_loc α) (l1 : Nat) (l2 : Nat) (t1 : wordSem.state α γ ffi) (m1 : word α → word_loc α) :
    word_xor_bytes a1 a2 l dm m = some m1 ∧
        wordSem.state.memory t1 = m ∧
          wordSem.state.mdomain t1 = dm ∧
            w2n l < wordSem.state.clock t1 ∧
              good_dimindex α ∧
                arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                  (∃ md, lookup XorLoop_location (wordSem.state.code t1) = some (4, XorLoop_code c, md)) ∧
                    get_var 0 t1 = some (Loc l1 l2) ∧
                      get_var 2 t1 = some (Word a2) ∧ get_var 4 t1 = some (Word a1) ∧ get_var 6 t1 = some (Word l) →
      ∃ ck max_stack,
        evaluate (XorLoop_code c, t1) =
            (some (Result (Loc l1 l2) [Word (n2w 0)]),
              { t1 with locals := LN, locals_size := some 0, stack_max := max_stack, memory := m1, clock := ck }) ∧
          (¬max_stack = wordSem.state.stack_max t1 →
            max_stack =
              OPTION_MAP2 MAX (wordSem.state.stack_max t1)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t1))
                  (lookup XorLoop_location (wordSem.state.stack_size t1)))) := by
  replayed

/- HOL4: op = MemOp XorByte ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_XorByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp XorByte →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: cut_state_opt (SOME ns) s = SOME x ⇒ cut_locals ns s = x -/
theorem cut_state_opt_IMP_cut_locals {α β : Type} [Nonempty α] [Nonempty β] (ns : spt Unit) (s : dataSem.state α β) (x : dataSem.state α β) :
    cut_state_opt (some ns) s = some x → cut_locals ns s = x := by
  hol4 ⟨⟩ (gvs [dataSem.cut_state_opt_def, dataSem.cut_state_def, data_to_word_gcProof.cut_locals_def, AllCaseEqs])

/- HOL4: op = MemOp ConfigGC ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ConfigGC {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp ConfigGC →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: do_app (MemOp (RefByte fl)) [Number i; Number (&w2n w)] s = Rval (v,s') ⇒
  ∃ptr.
    v = RefPtr T ptr ∧ ptr = (LEAST p. p ∉ domain s.refs) ∧ 0 ≤ i ∧
    s' =
    s with
    <|stack_max :=
        OPTION_MAP2 MAX s.stack_max
          (OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits (MemOp (RefByte fl)) [Number i; Number (&w2n w)])
             (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)); refs := insert ptr (ByteArray fl (REPLICATE (Num i) w)) s.refs; space := 0;
      safe_for_space :=
        (((Num i DIV (arch_size s.limits DIV 8) < 2 ** arch_size s.limits DIV arch_size s.limits ∧
           Num i DIV (arch_size s.limits DIV 8) + 1 < 2 ** s.limits.length_limit ∧ small_num s.limits.arch_64_bit i) ∧ no_thunks_in_refs s.refs ∧
          add_space_safe_args (space_consumed s (MemOp (RefByte fl)) [Number i; Number (&w2n w)]) [Number i; Number (&w2n w)] s) ∧
         the F
           (OPTION_MAP ($> s.limits.stack_limit)
              (OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits (MemOp (RefByte fl)) [Number i; Number (&w2n w)])
                 (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size))));
      peak_heap_length := heap_peak_args (space_consumed s (MemOp (RefByte fl)) [Number i; Number (&w2n w)]) [Number i; Number (&w2n w)] s|> -/
theorem do_app_RefByte_eq {ffi γ : Type} [Nonempty ffi] [Nonempty γ] (fl : Prop) (i : Int) (w : word (Fin 8)) (s : dataSem.state γ ffi) (v : dataSem.v) (s' : dataSem.state γ ffi) :
    do_app (MemOp (RefByte fl)) [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))] s = Rval (v, s') →
      ∃ ptr,
        v = dataSem.v.RefPtr True ptr ∧
          (ptr = LEAST fun p => ¬IN p (domain (dataSem.state.refs s))) ∧
            int_of_num 0 ≤ i ∧
              s' =
                { s with
                  stack_max :=
                    OPTION_MAP2 MAX (dataSem.state.stack_max s)
                      (OPTION_MAP2 HAdd.hAdd
                        (stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) (MemOp (RefByte fl))
                          [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))])
                        (OPTION_MAP2 HAdd.hAdd (size_of_stack (dataSem.state.stack s)) (dataSem.state.locals_size s))),
                  refs := sptree.insert ptr (bvlSem.ByteArray fl (REPLICATE (Num i) w)) (dataSem.state.refs s),
                  space := 0,
                  safe_for_space :=
                    ((Num i / (arch_size (dataSem.state.limits s) / 8) <
                            2 ^ arch_size (dataSem.state.limits s) / arch_size (dataSem.state.limits s) ∧
                          Num i / (arch_size (dataSem.state.limits s) / 8) + 1 <
                              2 ^ limits.length_limit (dataSem.state.limits s) ∧
                            small_num (limits.arch_64_bit (dataSem.state.limits s)) i) ∧
                        no_thunks_in_refs (dataSem.state.refs s) ∧
                          dataSem.state.safe_for_space s ∧
                            size_of_heap_args [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))] s +
                                space_consumed s (MemOp (RefByte fl))
                                  [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))] ≤
                              limits.heap_limit (dataSem.state.limits s)) ∧
                      the False
                        (OPTION_MAP (GT.gt (limits.stack_limit (dataSem.state.limits s)))
                          (OPTION_MAP2 HAdd.hAdd
                            (stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s)
                              (MemOp (RefByte fl)) [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))])
                            (OPTION_MAP2 HAdd.hAdd (size_of_stack (dataSem.state.stack s))
                              (dataSem.state.locals_size s)))),
                  peak_heap_length :=
                    MAX (dataSem.state.peak_heap_length s)
                      (size_of_heap_args [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))] s +
                        space_consumed s (MemOp (RefByte fl))
                          [dataSem.v.Number i, dataSem.v.Number (int_of_num (w2n w))]) } := by
  hol4 ⟨⟩ (simp_ [dataSem.do_app_def, dataSem.do_app_aux_def, dataSem.do_space_def, dataSem.do_stack_def, dataSem.lim_safe_def, dataLang.op_space_reset_def, dataSem.allowed_op_def, dataSem.consume_space_def, dataSem.check_lim_def, AllCaseEqs]
  \\ strip_tac
  \\ gvs []
  \\ simp_ [dataSem.state_component_equality, CONJ_COMM])

/- HOL4: (∃fl. op = MemOp (RefByte fl)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_RefByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fl, op = MemOp (RefByte fl)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: lookup x (set_var x y z).locals = SOME y -/
theorem lookup_set_var {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x : Nat) (y : word_loc α) (z : wordSem.state α β γ) :
    lookup x (wordSem.state.locals (wordSem.set_var x y z)) = some y := by
  hol4 ⟨⟩ (rw_ [wordSem.set_var_def, lookup_insert])

/- HOL4: lookup 0 (call_env (x::ts) a1 a2).locals = SOME x ∧ lookup 2 (call_env (x::y::ts) a1 a2).locals = SOME y ∧
  lookup 4 (call_env (x::y::z::ts) a1 a2).locals = SOME z -/
theorem lookup_2_call_env {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : word_loc α) (ts : List (word_loc α)) (a1 : Option Nat) (a2 : wordSem.state α β γ) (y : word_loc α) (z : word_loc α) :
    lookup 0 (wordSem.state.locals (call_env (x :: ts) a1 a2)) = some x ∧
      lookup 2 (wordSem.state.locals (call_env (x :: y :: ts) a1 a2)) = some y ∧
        lookup 4 (wordSem.state.locals (call_env (x :: y :: z :: ts) a1 a2)) = some z := by
  replayed

/- HOL4: ∀c l1 l2 s t locs a1 a2 x' xa i vv limit q r.
    state_rel c l1 l2 s t NONE locs ∧ cut_env (list_insert [a1; a2] x') s.locals = SOME xa ∧ get_vars [a1; a2] s.locals = SOME [Number (&i); vv] ∧
    get_var 1 t = SOME (Word (n2w (2 * i))) ∧ 2 * i < dimword (:α) ∧ evaluate (AllocVar c limit (list_insert [a1; a2] x'),t) = (q,r) ∧
    limit < dimword (:α) DIV 8 ⇒
    (q = SOME NotEnoughSpace ⇒
     r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
     (c.gc_kind ≠ None ∧ i < limit ∧ no_thunks_in_refs s.refs ⇒ s.limits.heap_limit < size_of_heap_args [Number (&i); vv] (cut_locals x' s) + (i + 1))) ∧
    (q ≠ SOME NotEnoughSpace ⇒
     i < limit ∧ state_rel c l1 l2 (s with <|locals := xa; space := i + 1|>) r NONE locs ∧ FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧
     r.code = t.code ∧ r.code_buffer = t.code_buffer ∧ r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem AllocVar_thm_binary {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (a1 : Nat) (a2 : Nat) (x' : spt Unit) (xa : spt v) (i : Nat) (vv : v) (limit : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env (list_insert [a1, a2] x') (dataSem.state.locals s) = some xa ∧
          dataSem.get_vars [a1, a2] (dataSem.state.locals s) = some [v.Number (int_of_num i), vv] ∧
            get_var 1 t = some (Word (n2w (2 * i))) ∧
              2 * i < dimword α ∧
                evaluate (AllocVar c limit (list_insert [a1, a2] x'), t) = (q, r) ∧ limit < dimword α / 8 →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                  i < limit ∧ no_thunks_in_refs (dataSem.state.refs s) →
                limits.heap_limit (dataSem.state.limits s) <
                  size_of_heap_args [v.Number (int_of_num i), vv] (cut_locals x' s) + (i + 1))) ∧
        (¬q = some NotEnoughSpace →
          i < limit ∧
            state_rel c l1 l2 { s with locals := xa, space := i + 1 } r none locs ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  hol4 ⟨c l1 l2 s t locs a1 a2 x' xa i vv limit q r⟩ (rpt gen_tac
  \\ strip_tac
  \\ drule_all AllocVar_thm_nary
  \\ simp_ [])

/- HOL4: op = MemOp RefArray ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_RefArray {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp RefArray →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed
hol4_add_simps «compiler_tag_mask_i2w»

/- HOL4: op = MemOp LengthByte ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LengthByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp LengthByte →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp Length ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Length {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp Length →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: assign c secn l dest (MemOp BoundsCheckArray) args names =
  case args of
    [] => (Skip,l)
  | [v1] => (Skip,l)
  | [v1; v2] =>
    (list_Seq
       [Assign 1 (let addr = real_addr c (adjust_var v1); header = Load addr; k = arch_width_bits c.arch_width − c.len_size in ShiftN Lsr header k);
        Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
        If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
  | v1::v2::v12::v13 => (Skip,l) -/
theorem assign_BoundsCheckArray (c : config) (secn : Nat) (l : Nat) (dest : Nat) (args : List Nat) (names : Option (spt Unit)) :
    assign c secn l dest (MemOp BoundsCheckArray) args names =
      match args with
      | [] => (Skip, l)
      | v1 :: v5 =>
        match v5 with
        | [] => (Skip, l)
        | v2 :: v9 =>
          match v9 with
          | [] =>
            (list_Seq
                [Assign 1
                    (let addr := data_to_word.real_addr c (adjust_var v1);
                    let header := Load addr;
                    let k :=
                      arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                        data_to_word.recordtype.config.seldef.len_size c;
                    Shift Lsr header (Const (int_of_num k))),
                  Assign 3
                    (data_to_word.ShiftVar (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) ast.Ror (adjust_var v2)
                      1),
                  If Lower 3 (Reg 1) (Assign (adjust_var dest) (Const (int_of_num 2)))
                    (Assign (adjust_var dest) (Const (int_of_num 0)))],
              l)
          | _ :: _ => (Skip, l) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> rfl

/- HOL4: op = MemOp BoundsCheckArray ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoundsCheckArray_2 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp BoundsCheckArray →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: assign c secn l dest (MemOp (BoundsCheckByte leq)) args names =
  case args of
    [] => (Skip,l)
  | [v1] => (Skip,l)
  | [v1; v2] =>
    (list_Seq
       [Assign 1
          (let
             addr = real_addr c (adjust_var v1);
             header = Load addr;
             extra = if arch_width_bits c.arch_width = 32 then 2 else 3;
             k = arch_width_bits c.arch_width − c.len_size − extra
           in
             Op Sub [ShiftN Lsr header k; Const (&arch_bytes c.arch_width)]); Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
        (if leq then If NotLower 1 (Reg 3) else If Lower 3 (Reg 1)) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
  | v1::v2::v12::v13 => (Skip,l) -/
theorem assign_BoundsCheckByte (c : config) (secn : Nat) (l : Nat) (dest : Nat) (leq : Prop) (args : List Nat) (names : Option (spt Unit)) :
    assign c secn l dest (MemOp (BoundsCheckByte leq)) args names =
      match args with
      | [] => (Skip, l)
      | v1 :: v5 =>
        match v5 with
        | [] => (Skip, l)
        | v2 :: v9 =>
          match v9 with
          | [] =>
            (list_Seq
                [Assign 1
                    (let addr := data_to_word.real_addr c (adjust_var v1);
                    let header := Load addr;
                    let extra :=
                      if arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = 32 then 2 else 3;
                    let k :=
                      arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                          data_to_word.recordtype.config.seldef.len_size c -
                        extra;
                    Op asm.Sub
                      [Shift Lsr header (Const (int_of_num k)),
                        Const (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)))]),
                  Assign 3
                    (data_to_word.ShiftVar (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) ast.Ror (adjust_var v2)
                      1),
                  (if leq then If NotLower 1 (Reg 3) else If Lower 3 (Reg 1))
                    (Assign (adjust_var dest) (Const (int_of_num 2))) (Assign (adjust_var dest) (Const (int_of_num 0)))],
              l)
          | _ :: _ => (Skip, l) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> try rfl
  rcases c with ⟨_, _, _, _, aw⟩
  cases aw <;> rfl

/- HOL4: (∃leq. op = MemOp (BoundsCheckByte leq)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoundsCheckByte_2 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ leq, op = MemOp (BoundsCheckByte leq)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: n2w (k + w2n bytes_in_word) ≪ 3 + (-1w * bytes_in_word) ≪ 3 = n2w (8 * k) -/
theorem bit_len_lemma {α : Type} [Nonempty α] (k : Nat) :
    (word_add (word_lsl (n2w (k + w2n (bytes_in_word : word α))) 3)
          (word_lsl (word_mul (word_2comp (n2w 1)) bytes_in_word) 3) :
        word α) =
      n2w ((8 : Nat) * k) := by
  hol4 ⟨⟩ (rewrite_tac [WORD_MUL_LSL, GSYM WORD_LEFT_ADD_DISTRIB]
  \\ rewrite_tac [GSYM word_add_n2w, n2w_w2n, GSYM WORD_NEG_MUL, GSYM WORD_ADD_ASSOC, WORD_ADD_RINV, WORD_ADD_0]
  \\ simp_ [word_mul_n2w])

/- HOL4: assign c secn l dest (MemOp BoundsCheckBit) args names =
  case args of
    [] => (Skip,l)
  | [v1] => (Skip,l)
  | [v1; v2] =>
    (list_Seq
       [Assign 1
          (let
             addr = real_addr c (adjust_var v1);
             header = Load addr;
             extra = if arch_width_bits c.arch_width = 32 then 2 else 3;
             k = arch_width_bits c.arch_width − c.len_size − extra
           in
             ShiftN Lsl (Op Sub [ShiftN Lsr header k; Const (&arch_bytes c.arch_width)]) 3);
        Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
        If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
  | v1::v2::v12::v13 => (Skip,l) -/
theorem assign_BoundsCheckBit (c : config) (secn : Nat) (l : Nat) (dest : Nat) (args : List Nat) (names : Option (spt Unit)) :
    assign c secn l dest (MemOp BoundsCheckBit) args names =
      match args with
      | [] => (Skip, l)
      | v1 :: v5 =>
        match v5 with
        | [] => (Skip, l)
        | v2 :: v9 =>
          match v9 with
          | [] =>
            (list_Seq
                [Assign 1
                    (let addr := data_to_word.real_addr c (adjust_var v1);
                    let header := Load addr;
                    let extra :=
                      if arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = 32 then 2 else 3;
                    let k :=
                      arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                          data_to_word.recordtype.config.seldef.len_size c -
                        extra;
                    Shift Lsl
                      (Op asm.Sub
                        [Shift Lsr header (Const (int_of_num k)),
                          Const (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)))])
                      (Const (int_of_num 3))),
                  Assign 3
                    (data_to_word.ShiftVar (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) ast.Ror (adjust_var v2)
                      1),
                  If Lower 3 (Reg 1) (Assign (adjust_var dest) (Const (int_of_num 2)))
                    (Assign (adjust_var dest) (Const (int_of_num 0)))],
              l)
          | _ :: _ => (Skip, l) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> try rfl
  rcases c with ⟨_, _, _, _, aw⟩
  cases aw <;> rfl

/- HOL4: op = MemOp BoundsCheckBit ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoundsCheckBit_2 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp BoundsCheckBit →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed
hol4_add_simps «compiler_Smallnum_i2w»

/- HOL4: do_app (MemOp Ref) vals x =
  case consume_space (LENGTH vals + 1) x of
    NONE => Rerr (Rabort Rtype_error)
  | SOME s1 =>
    Rval
      (RefPtr T (LEAST ptr. ptr ∉ domain s1.refs),
       s1 with
       <|refs := insert (LEAST ptr. ptr ∉ domain s1.refs) (ValueArray vals) s1.refs;
         safe_for_space := (do_stack (MemOp Ref) vals (do_lim_safe s1 (MemOp Ref) vals)).safe_for_space;
         stack_max := (do_stack (MemOp Ref) vals (do_lim_safe s1 (MemOp Ref) vals)).stack_max|>) -/
theorem do_app_Ref {α β : Type} [Nonempty α] [Nonempty β] (vals : List v) (x : dataSem.state α β) :
    do_app (MemOp Ref) vals x =
      match consume_space (LENGTH vals + 1) x with
      | none => Rerr (Rabort Rtype_error)
      | some s1 =>
        Rval
          (v.RefPtr True (LEAST fun ptr => ¬IN ptr (domain (dataSem.state.refs s1))),
            { s1 with
              stack_max := dataSem.state.stack_max (do_stack (MemOp Ref) vals (do_lim_safe s1 (MemOp Ref) vals)),
              refs :=
                sptree.insert (LEAST fun ptr => ¬IN ptr (domain (dataSem.state.refs s1))) (ValueArray vals)
                  (dataSem.state.refs s1),
              safe_for_space :=
                dataSem.state.safe_for_space (do_stack (MemOp Ref) vals (do_lim_safe s1 (MemOp Ref) vals)) }) := by
  hol4 ⟨⟩ (fs [do_app_def, do_app_aux_def, do_space_def, data_space.op_space_req_def, dataLang.op_space_reset_def, do_stack_def, stack_consumed_def, allowed_op_def, consume_space_def]
  \\ rw_ []
  \\ Cases_on vals
  \\ fs [])

/- HOL4: op = MemOp Ref ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Ref {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp Ref →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp Update ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Update {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp Update →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp El ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_El {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp El →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp UpdateByte ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_UpdateByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp UpdateByte →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = MemOp DerefByte ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_DerefByte {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp DerefByte →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: get_var v t = SOME (Word w) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  word_exp t (real_bit_offset c v) = SOME (Word (w ⋙ 4)) -/
theorem get_real_bit_offset_lemma {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (v : Nat) (t : wordSem.state α γ ffi) (w : word α) (c : config) :
    get_var v t = some (Word w) ∧
        good_dimindex α ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      word_exp t (real_bit_offset c v) = some (Word (word_lsr w 4)) := by
  replayed

/- HOL4: i < dimindex (:α) ⇒ (b2w b ' i ⇔ i = 0 ∧ b) -/
theorem b2w_index {α : Type} [Nonempty α] (i : Nat) (b : Prop) :
    i < dimindex α → fcp_index (b2w b : word α) i = (i = 0 ∧ b) := by
  replayed

/- HOL4: small_int (dimindex (:α)) (&n) ∧ good_dimindex (:α) ⇒
  Smallnum (&n) ⋙ 4 = n2w (n DIV 8) ∧ 32 ≤ dimindex (:α) ∧ w2n (7w && Smallnum (&n) ⋙ 1) = n MOD 8 ∧ n MOD 8 < dimindex (:α) ∧
  (∀b. 1w && w2w b ⋙ (n MOD 8) = b2w (b ' (n MOD 8))) ∧ ∀b x. w2w (w2w b && ¬(1w ≪ (n MOD 8)) ‖ b2w x ≪ (n MOD 8)) = (n MOD 8 :+ x) b -/
theorem deref_bit_lemma {α : Type} [Nonempty α] (n : Nat) :
    small_int (dimindex α) (int_of_num n) ∧ good_dimindex α →
      (word_lsr (Smallnum (int_of_num n)) 4 : word α) = n2w (n / (8 : Nat)) ∧
        32 ≤ dimindex α ∧
          w2n (word_and (n2w 7) (word_lsr (Smallnum (int_of_num n)) 1) : word α) = n % (8 : Nat) ∧
            n % (8 : Nat) < dimindex α ∧
              (∀ (b : word (Fin 8)),
                  (word_and (n2w 1) (word_lsr (w2w b) (n % (8 : Nat))) : word α) = b2w (fcp_index b (n % (8 : Nat)))) ∧
                ∀ (b : word (Fin 8)) (x : Prop),
                  w2w
                      (word_or (word_and (w2w b) (word_1comp (word_lsl (n2w 1) (n % (8 : Nat)))))
                          (word_lsl (b2w x) (n % (8 : Nat))) :
                        word α) =
                    FCP_UPDATE (n % (8 : Nat)) x b := by
  exact Aux.M19Hand.deref_bit n

/- HOL4: op = MemOp DerefBit ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_DerefBit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp DerefBit →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: tag < 2 ∧ good_dimindex (:α) ⇒ n2w (2 * tag) ⋙ 1 = b2w (tag = 1) -/
theorem bool_tag_lsr {α : Type} [Nonempty α] (tag : Nat) :
    tag < 2 ∧ good_dimindex α → (word_lsr (n2w ((2 : Nat) * tag)) 1 : word α) = b2w (tag = 1) := by
  replayed

/- HOL4: op = MemOp UpdateBit ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_UpdateBit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp UpdateBit →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  replayed

/- HOL4: op = MemOp BoundsCheckArray ∨ op = MemOp BoundsCheckBit ∨ (∃leq. op = MemOp (BoundsCheckByte leq)) ∨ op = MemOp ConfigGC ∨
  (∃new_flag. op = MemOp (CopyByte new_flag) ∧ ¬new_flag) ∨ op = MemOp (CopyByte T) ∨ op = MemOp (CopyWord F) ∨ op = MemOp (CopyWord T) ∨ op = MemOp DerefBit ∨
  op = MemOp DerefByte ∨ op = MemOp El ∨ op = MemOp FinaliseCons ∨ op = MemOp Length ∨ op = MemOp LengthByte ∨ (∃t k. op = MemOp (MutCons t k)) ∨
  op = MemOp Ref ∨ op = MemOp RefArray ∨ (∃fl. op = MemOp (RefByte fl)) ∨ (∃neq. op = MemOp (ScanByte neq)) ∨ (∃b cmp. op = MemOp (StringCmp b cmp)) ∨
  op = MemOp Update ∨ op = MemOp UpdateBit ∨ op = MemOp UpdateByte ∨ op = MemOp UpdateCons ∨ op = MemOp XorByte ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = MemOp BoundsCheckArray ∨
        op = MemOp BoundsCheckBit ∨
          (∃ leq, op = MemOp (BoundsCheckByte leq)) ∨
            op = MemOp ConfigGC ∨
              (∃ new_flag, op = MemOp (CopyByte new_flag) ∧ ¬new_flag) ∨
                op = MemOp (CopyByte True) ∨
                  op = MemOp (CopyWord False) ∨
                    op = MemOp (CopyWord True) ∨
                      op = MemOp DerefBit ∨
                        op = MemOp DerefByte ∨
                          op = MemOp El ∨
                            op = MemOp FinaliseCons ∨
                              op = MemOp Length ∨
                                op = MemOp LengthByte ∨
                                  (∃ t k, op = MemOp (MutCons t k)) ∨
                                    op = MemOp Ref ∨
                                      op = MemOp RefArray ∨
                                        (∃ fl, op = MemOp (RefByte fl)) ∨
                                          (∃ neq, op = MemOp (ScanByte neq)) ∨
                                            (∃ b cmp, op = MemOp (StringCmp b cmp)) ∨
                                              op = MemOp Update ∨
                                                op = MemOp UpdateBit ∨
                                                  op = MemOp UpdateByte ∨ op = MemOp UpdateCons ∨ op = MemOp XorByte →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃m. op = MemOp m) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_MemOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ m, op = MemOp m) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

end data_to_word_assign_memProof
