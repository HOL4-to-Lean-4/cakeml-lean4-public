import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Proofs.DataToWordBignumProof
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
import CakeML.Replay.DataToWordBignumProofs19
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
hol4_ancestors «data_to_word_assign_commonProof» «wordConvs» «word_simpProof» «word_gcFunctions» «gc_shared» «word_bignumProof» «wordLang» «word_bignum» «backendProps» «alignment» «semanticsProps» «set_sep» «While» «wordProps» «data_to_word_bignumProof» «dataProps» «int_bitwise» «data_to_word» «dataSem» «data_to_word_gcProof» «data_to_word_memoryProof» «backend_common» «wordSem» «reg_alloc» «alist» «word_simp» «mllist» «integer_word» «words» «finite_map» «mc_multiword» «tailrec» «ast» «stackLang» «misc» «semanticPrimitives» «typeSound» «lprefix_lub» «semantics» «evaluateProps» «evaluate» «asm» «word_depthProof» «dataLang» «multiword» «word_to_word» «word_depth» «bvlSem» «data_space» «data_live» «data_simp» «gen_gc_partial» «copying_gc» «gen_gc» «labSem» «gc_combined» «mlstring» «sptree» «fpSem» «ffi» «machine_ieee» «ml_monadBase» «state_transformer» «mergesort» «sorting» «indexedLists» «toto» «namespace» «integer» «string» «bit» «comparison» «relation» «pair» «option» «llist» «rich_list» «pred_set» «list» «container» «combin» «byte» «bag» «bitstring» «arithmetic» «blast» «address» «path» «res_quan» «typeSoundInvariants» «typeSysProps» «weakening» «semanticPrimitivesProps» «namespaceProps» «typeSystem» «primSemEnv» «primTypes» «cmlPtreeConversion» «lexer_fun» «closLang» «qualified» «word_inst» «word_copy» «word_unreach» «word_cse» «word_remove» «word_alloc» «clos_to_bvl» «closSem» «bvl» «labLang» «targetSem» «tokenUtils» «gram» «ASCIInumbers» «tokens» «location» «balanced_map» «linear_scan» «bvl_jump» «clos_mti» «clos_call» «clos_known» «clos_number» «clos_annotate» «flatLang» «asmProps» «lab_to_target» «grammar» «db_vars» «clos_op» «clos_fvs» «clos_letop» «clos_ticks» «asmSem» «lab_filter»
hol4_simps «db_vars».«mk_Union_Empty» «db_vars».«has_var_def» «db_vars».«has_var_mk_Union» «db_vars».«has_var_list_mk_Union» «db_vars».«has_var_vars_flatten» «lab_to_target».«compile_shmem_def» «lab_to_target».«sec_ok_light_def» «lab_to_target».«zero_labs_acc_of_def» «asmProps».«upd_pc_simps» «asmProps».«binop_upd_consts» «asmProps».«arith_upd_consts» «asmProps».«fp_upd_consts» «asmProps».«asm_consts» «flatLang».«encode_ctor_tag_small» «clos_annotate».«HD_shift» «clos_known».«merge_def» «clos_mti».«compile_nil» «gram».«isLongModidT_def» «tokenUtils».«isInt_def» «tokenUtils».«isString_def» «tokenUtils».«isAlphaT_def» «tokenUtils».«isSymbolT_def» «tokenUtils».«isAlphaSym_def» «tokenUtils».«isTyvarT_def» «tokenUtils».«isWhitespaceT_def» «tokenUtils».«isCharT_def» «tokenUtils».«isWordT_def» «tokenUtils».«isLongidT_def» «tokenUtils».«destLongidT_def» «tokenUtils».«destLongidT_EQ_SOME» «tokenUtils».«destTyvarPT_def» «tokenUtils».«destLf_def» «tokenUtils».«destTOK_def» «tokenUtils».«destAlphaT_def» «tokenUtils».«destAlphaT_EQ_SOME» «tokenUtils».«destSymbolT_def» «tokenUtils».«destSymbolT_EQ_SOME» «tokenUtils».«destIntT_def» «tokenUtils».«destCharT_def» «tokenUtils».«destStringT_def» «tokenUtils».«destWordT_def» «tokenUtils».«destFFIT_def» «tokenUtils».«destREPLIDT_def» «labLang».«Section_num_def» «labLang».«Section_lines_def» «labLang».«Section_metadata_def» «closSem».«opw_lookup_def» «closSem».«exp_alt_size_def» «closSem».«exp3_alt_size» «closSem».«evaluate_app_NIL» «clos_to_bvl».«partial_app_tag_neq_closure_tag» «clos_to_bvl».«clos_tag_shift_nil_tag» «clos_to_bvl».«clos_tag_shift_cons_tag» «clos_to_bvl».«compile_op_def» «clos_to_bvl».«mk_const_def» «clos_to_bvl».«mk_label_def» «clos_to_bvl».«mk_el_def» «word_alloc».«apply_nummap_key_def» «word_alloc».«apply_colour_exp_def» «word_alloc».«apply_colour_imm_def» «word_alloc».«apply_colour_inst_def» «word_alloc».«apply_colour_def» «lexer_fun».«read_while_EMPTY» «cmlPtreeConversion».«destFFIop_def» «cmlPtreeConversion».«ptree_ModPath_LongidT» «typeSystem».«t_of_def» «typeSystem».«supported_test_def» «typeSystem».«supported_arith_def» «typeSystem».«supported_conversion_def» «namespaceProps».«mk_id_11» «namespaceProps».«id_to_mods_mk_id» «namespaceProps».«id_to_namemods_mk_id» «namespaceProps».«nsLookup_nsEmpty» «namespaceProps».«nsLookupMod_nsEmpty» «namespaceProps».«nsOpen_nil» «namespaceProps».«nsOpen_cons» «namespaceProps».«nsAppend_nsEmpty» «namespaceProps».«alist_to_ns_nil» «namespaceProps».«nsSub_nsEmpty» «namespaceProps».«nsAll_nsEmpty» «namespaceProps».«nsAll2_nsEmpty» «namespaceProps».«nsDom_nsEmpty» «namespaceProps».«nsDomMod_nsEmpty» «namespaceProps».«nsMap_nsEmpty» «namespaceProps».«nsBind_nsEmpty» «namespaceProps».«alist_to_ns_cons» «namespaceProps».«nsAppend_nsBind» «namespaceProps».«nsAppend_alist_to_ns» «namespaceProps».«nsAppend_assoc» «namespaceProps».«nsLookup_nsBind» «namespaceProps».«nsAppend_nsSing» «namespaceProps».«nsLookup_nsSing» «namespaceProps».«nsAll_nsSing» «namespaceProps».«nsAll2_nsSing» «namespaceProps».«nsMap_nsSing» «namespaceProps».«nsLookupMod_nsSing» «namespaceProps».«nsBind_11» «namespaceProps».«nsDom_nsBind» «namespaceProps».«nsDom_nsSing» «namespaceProps».«nsDomMod_nsBind» «namespaceProps».«nsDomMod_nsSing» «namespaceProps».«nsLookupMod_alist_to_ns» «namespaceProps».«alist_to_ns_11» «namespaceProps».«nsDom_alist_to_ns» «namespaceProps».«nsLookup_nsLift_append» «namespaceProps».«nsDom_nsAppend_alist» «namespaceProps».«eALL_T» «namespaceProps».«nsAll_nsLift» «namespaceProps».«nsAll2_nsLift» «namespaceProps».«nsMap_alist_to_ns» «namespaceProps».«nsMap_I» «namespaceProps».«nsDomMod_alist_to_ns» «semanticPrimitivesProps».«with_same_v» «semanticPrimitivesProps».«unchanged_env» «semanticPrimitivesProps».«Boolv_11» «semanticPrimitivesProps».«extend_dec_env_assoc» «semanticPrimitivesProps».«shift_lookup_def» «semanticPrimitivesProps».«do_shift_def» «semanticPrimitivesProps».«do_word_op_def» «semanticPrimitivesProps».«do_word_to_int_def» «semanticPrimitivesProps».«do_word_from_int_def» «semanticPrimitivesProps».«lit_same_type_refl» «semanticPrimitivesProps».«map_error_result_def» «semanticPrimitivesProps».«map_error_result_Rtype_error» «semanticPrimitivesProps».«map_error_result_I» «semanticPrimitivesProps».«map_result_def» «semanticPrimitivesProps».«map_result_Rval» «semanticPrimitivesProps».«map_result_Rerr» «semanticPrimitivesProps».«exc_rel_def» «semanticPrimitivesProps».«exc_rel_raise1» «semanticPrimitivesProps».«exc_rel_raise2» «semanticPrimitivesProps».«exc_rel_type_error1» «semanticPrimitivesProps».«exc_rel_type_error2» «semanticPrimitivesProps».«exc_rel_refl» «semanticPrimitivesProps».«result_rel_def» «semanticPrimitivesProps».«result_rel_Rval» «semanticPrimitivesProps».«result_rel_Rerr1» «semanticPrimitivesProps».«result_rel_Rerr2» «semanticPrimitivesProps».«result_rel_refl» «semanticPrimitivesProps».«every_error_result_def» «semanticPrimitivesProps».«every_result_def» «semanticPrimitivesProps».«map_sv_def» «semanticPrimitivesProps».«dest_Refv_def» «semanticPrimitivesProps».«is_Refv_def» «semanticPrimitivesProps».«sv_every_def» «semanticPrimitivesProps».«sv_rel_def» «semanticPrimitivesProps».«sv_rel_refl» «semanticPrimitivesProps».«store_v_vs_def» «semanticPrimitivesProps».«map_match_def» «semanticPrimitivesProps».«ctors_of_tdef_def» «semanticPrimitivesProps».«ctors_of_dec_def» «semanticPrimitivesProps».«FV_def» «semanticPrimitivesProps».«FV_dec_def» «semanticPrimitivesProps».«nat_to_v_11» «weakening».«weak_ns_mods_refl» «typeSysProps».«unchanged_tenv» «typeSysProps».«union_decls_assoc» «typeSysProps».«union_decls_mods» «typeSysProps».«union_decls_empty» «typeSysProps».«extend_dec_tenv_assoc» «typeSysProps».«tenv_val_ok_nsEmpty» «typeSysProps».«tenv_ctor_ok_nsEmpty» «typeSysProps».«tenv_abbrev_ok_nsEmpty» «typeSysProps».«tenv_ok_empty» «typeSysProps».«tenv_ctor_ok_merge» «typeSysProps».«bind_tvar_rewrites» «typeSysProps».«bind_tvar0» «typeSysProps».«num_tvs_bind_var_list» «typeSysProps».«num_tvs_db_merge» «typeSysProps».«num_tvs_deBruijn_subst_tenvE» «typeSysProps».«type_ds_empty» «typeSysProps».«type_ds_sing» «typeSysProps».«type_prog_empty» «typeSysProps».«type_prog_sing» «typeSysProps».«tenv_names_def» «mlstring».«strlen_def» «mlstring».«strsub_def» «mlstring».«concat_nil» «mlstring».«explode_aux_def» «mlstring».«explode_thm» «mlstring».«explode_implode» «mlstring».«implode_explode» «mlstring».«explode_11» «mlstring».«LENGTH_explode» «mlstring».«strlen_implode» «mlstring».«substring_full» «mlstring».«strcat_assoc» «mlstring».«strcat_nil» «mlstring».«mlstring_common_prefix» «mlstring».«mlstring_common_char_prefix» «mlstring».«mlstring_common_suffix» «mlstring».«explode_strcat» «mlstring».«strlen_strcat» «mlstring».«explode_toString» «mlstring».«strlen_toString» «mlstring».«substring_0» «mlstring».«ALL_DISTINCT_MAP_implode» «mlstring».«ALL_DISTINCT_MAP_explode» «mlstring».«concat_sing» «mlstring».«char_to_word8_def» «mlstring».«word8_to_char_def» «labSem».«is_Label_def» «labSem».«reg_imm_def» «labSem».«arith_upd_def» «labSem».«fp_upd_def» «labSem».«mem_op_def» «labSem».«asm_inst_def» «gen_gc_partial».«has_old_ptr_simp» «gen_gc_partial».«heap_length_to_gen_heap_list» «gen_gc_partial».«el_length_not_zero» «gen_gc_partial».«heap_restrict_NIL» «gen_gc_partial».«to_gen_heap_NIL» «gen_gc_partial».«to_gen_heap_list_NIL» «gen_gc_partial».«f_old_ptrs_finite» «gen_gc_partial».«f_old_ptrs_finite_open» «gen_gc_partial».«isSomeDataElement_to_gen_heap_list» «gen_gc_partial».«heap_length_to_gen_heap_element» «gen_gc_partial».«isSomeDataElement_heap_lookup_heap_expand» «gen_gc_partial».«el_length_to_gen_heap_element» «bvlSem».«do_cmp_def» «bvlSem».«bvl_do_app_Ref» «bvlSem».«bvl_do_app_Cons» «word_depthProof».«option_le_X_MAX_X» «word_depthProof».«OPTION_MAP2_MAX_IDEMPOT» «word_depthProof».«OPTION_MAP2_SOME_0» «asm».«is_load_def» «evaluate».«list_result_def» «evaluateProps».«no_ptr_eq_def» «evaluateProps».«dest_IO_event_def» «evaluateProps».«io_events_mono_refl» «evaluateProps».«list_result_eq_Rval» «evaluateProps».«list_result_eq_Rerr» «evaluateProps».«result_rel_list_result» «evaluateProps».«evaluate_nil» «evaluateProps».«evaluate_decs_nil» «evaluateProps».«do_eval_NONE» «typeSound».«v_unchanged» «semanticPrimitives».«one_con_check_def» «semanticPrimitives».«dest_Litv_def» «semanticPrimitives».«the_Litv_IntLit_def» «semanticPrimitives».«the_Litv_Word8_def» «semanticPrimitives».«the_Litv_Word64_def» «semanticPrimitives».«the_Litv_Float64_def» «semanticPrimitives».«the_Litv_Char_def» «semanticPrimitives».«the_Boolv_def» «semanticPrimitives».«num_cmp_def» «semanticPrimitives».«int_cmp_def» «semanticPrimitives».«str_cmp_def» «misc».«append_thm» «misc».«SmartAppend_def» «misc».«append_SmartAppend» «misc».«MAP_FST_I_PAIR_MAP» «misc».«MAX_LIST_APPEND» «misc».«MAX_LIST_SNOC» «misc».«max3_def» «misc».«domain_nat_set_from_list» «misc».«find_index_ALL_DISTINCT_EL» «misc».«EVERY2_RC_same» «misc».«I_PERMUTES» «misc».«FUN_FMAP_FAPPLY_FEMPTY_FAPPLY» «misc».«LESS_1» «misc».«num_from_hex_string_num_to_hex_string» «misc».«MAPi_ID» «misc».«OPT_MMAP_SOME» «misc».«CHR_w2n_n2w_ORD_simp» «misc».«n2w_ORD_CHR_w2n_simp» «misc».«FIELDS_NEQ_NIL» «misc».«splitlines_nil» «misc».«splitlines_eq_nil» «misc».«plus_0_I» «misc».«OPTION_MAP_I» «misc».«is_subseq_refl» «misc».«is_subseq_nil» «misc».«EVEN_make_even» «misc».«v2w_32_F» «misc».«v2w_32_T» «misc».«fmap_update_def» «ast».«every_exp_def» «mllist».«sort_MEM» «mllist».«sort_LENGTH» «mllist».«sort_set» «word_simp».«all_names_def» «wordSem».«is_word_def» «wordSem».«get_word_def» «wordSem».«bad_fun_return_def» «wordSem».«cont_loop_def» «wordSem».«exit_loop_def» «data_to_word_memoryProof».«ref_ptr_annot_def» «data_to_word_memoryProof».«ThunkBlock_11» «data_to_word_memoryProof».«find_ref_def» «data_to_word_memoryProof».«data_up_to_APPEND» «data_to_word_memoryProof».«isDataElement_lemmas» «data_to_word_memoryProof».«LENGTH_write_bytes» «data_to_word_memoryProof».«small_num_small_int» «data_to_word_memoryProof».«small_int_w2n» «data_to_word_memoryProof».«v_same_type_def» «data_to_word_memoryProof».«v_depth_def» «data_to_word_memoryProof».«elements_list_def» «data_to_word_memoryProof».«bit_pattern_1100» «data_to_word_memoryProof».«LUPDATE_REPLICATE» «data_to_word_memoryProof».«BlockRep_heap_length» «data_to_word_memoryProof».«word_cond_add_def» «data_to_word_gcProof».«compiler_adjust_set» «data_to_word_gcProof».«ABS_w2n» «data_to_word_gcProof».«get_var_set_var» «data_to_word_gcProof».«set_var_set_var» «data_to_word_gcProof».«toAList_LN» «data_to_word_gcProof».«adjust_set_LN» «data_to_word_gcProof».«adjust_var_eq_numeral» «data_to_word_gcProof».«adjust_var_NEQ_0» «data_to_word_gcProof».«adjust_var_NEQ» «data_to_word_gcProof».«three_not_0» «data_to_word_gcProof».«shift_length_NOT_ZERO» «data_to_word_gcProof».«code_oracle_rel_NextFree» «data_to_word_gcProof».«adjust_var_NOT_0» «data_to_word_gcProof».«inc_clock_0» «data_to_word_gcProof».«inc_clock_inc_clock» «data_to_word_gcProof».«mk_loc_jmup_exc_inc_clock» «data_to_word_gcProof».«loc_ok_def» «data_to_word_gcProof».«get_vars_termdep» «data_to_word_gcProof».«join_env_locals_insert_odd» «data_to_word_gcProof».«join_env_locals_insert_dest_odd» «data_to_word_gcProof».«MustTerminate_limit_NOT_0» «data_to_word_gcProof».«memory_rel_Temp» «data_to_word_gcProof».«adjust_var_not_15» «dataSem».«do_cmp_def» «dataSem».«lim_safe_part_def» «dataSem».«lim_safe_def» «dataSem».«do_lim_safe» «dataSem».«install_sfs_def» «dataSem».«set_vars_clock» «data_to_word».«lookup_word_op_def» «dataProps».«OPTION_MAP2_ADD_SOME_0» «dataProps».«OPTION_MAP2_MAX_CANCEL» «dataProps».«OPTION_MAP2_NONE» «dataProps».«the_NONE» «dataProps».«initial_state_simp» «dataProps».«initial_state_with_simp» «dataProps».«lim_safe_eq» «dataProps».«do_stack_const» «dataProps».«Boolv_11» «dataProps».«s_peak_heap» «dataProps».«FUNPOW_dec_clock_code» «dataProps».«set_var_const» «dataProps».«set_vars_const» «dataProps».«set_vars_with_const» «dataProps».«call_env_const» «dataProps».«push_env_const» «dataProps».«with_same_clock» «dataProps».«dec_clock_const» «dataProps».«add_space_const» «dataProps».«get_code_labels_def» «data_to_word_bignumProof».«lt_dimindex_MOD_dimword» «wordProps».«state_const» «wordProps».«PAIR_MAP_EQ_PAIR» «wordProps».«OPTION_CASE_OPTION_MAP» «wordProps».«get_var_with_const» «wordProps».«get_vars_with_const» «wordProps».«set_var_const» «wordProps».«set_var_with_const» «wordProps».«unset_var_const» «wordProps».«unset_var_with_const» «wordProps».«set_vars_const» «wordProps».«set_vars_with_const» «wordProps».«get_store_with_const» «wordProps».«set_store_const» «wordProps».«set_store_with_const» «wordProps».«push_env_const» «wordProps».«push_env_with_const» «wordProps».«pop_env_with_const» «wordProps».«call_env_const» «wordProps».«call_env_with_const» «wordProps».«flush_state_const» «wordProps».«flush_state_with_const» «wordProps».«has_space_with_const» «wordProps».«gc_with_const» «wordProps».«alloc_with_const» «wordProps».«get_fp_var_with_const» «wordProps».«set_fp_var_const» «wordProps».«set_fp_var_with_const» «wordProps».«mem_load_with_const» «wordProps».«mem_store_with_const» «wordProps».«word_exp_with_const» «wordProps».«assign_with_const» «wordProps».«inst_with_const» «wordProps».«jump_exc_with_const» «wordProps».«get_var_imm_with_const» «wordProps».«dec_clock_const» «wordProps».«sh_mem_set_var_with_const» «wordProps».«sh_mem_load_with_const» «wordProps».«sh_mem_load_byte_with_const» «wordProps».«sh_mem_load16_with_const» «wordProps».«sh_mem_load32_with_const» «wordProps».«sh_mem_store_with_const» «wordProps».«sh_mem_store_byte_with_const» «wordProps».«sh_mem_store16_with_const» «wordProps».«sh_mem_store32_with_const» «wordProps».«share_inst_with_const» «wordProps».«cut_state_with_const» «wordProps».«get_var_set_store» «wordProps».«get_var_set_fp_var» «wordProps».«with_locals_same_clock» «wordProps».«epoch_append_not_nil» «wordProps».«epoch_append_SING» «wordProps».«epoch_append_LENGTH» «wordProps».«shift_seq_0» «wordProps».«with_same_compile_oracle» «wordProps».«drop_trace_NIL_epoch» «wordProps».«drop_trace_new_epoch» «wordProps».«ptr_eq_trace_not_nil» «wordProps».«ptr_eq_trace_LENGTH_NOT_0» «wordProps».«trace_agrees_NIL» «wordProps».«ptr_eq_trace_prefix_refl» «wordProps».«ptr_eq_trace_prefix_NIL» «wordProps».«ptr_eq_trace_prefix_NIL_epoch» «wordProps».«ptr_eq_epochs_LENGTH» «wordProps».«inc_clock_0» «wordProps».«inc_clock_inc_clock» «wordProps».«word_cmp_Word_Word» «backendProps».«SND_pure_co» «backendProps».«FST_pure_co» «backendProps».«option_le_def» «backendProps».«option_le_refl» «backendProps».«option_le_SOME_0» «wordLang».«cutsets_max_def» «word_bignumProof».«array_write_cancel» «word_bignumProof».«reg_write_cancel» «word_bignumProof».«clock_write_simp» «word_bignumProof».«dec_clock_write_simp» «word_bignumProof».«reg_write_simp» «word_bignumProof».«array_write_simp» «word_bignumProof».«delete_vars_simp» «word_bignumProof».«FLOOKUP_DOMSUB» «gc_shared».«heap_length_NIL» «gc_shared».«heap_split_0» «word_gcFunctions».«shift_length_has_fp_ops» «word_gcFunctions».«word_gc_fun_assum_has_fp_ops» «word_gcFunctions».«word_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_has_fp_ops» «word_gcFunctions».«word_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_list_has_fp_ops» «word_gcFunctions».«word_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_roots_has_fp_ops» «word_gcFunctions».«word_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_refs_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_ref_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_full_gc_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_full_has_fp_ops» «word_gcFunctions».«word_gen_gc_has_fp_ops» «word_gcFunctions».«glob_real_has_fp_ops» «word_gcFunctions».«word_gc_fun_has_fp_ops» «word_simpProof».«evaluate_drop_consts» «wordConvs».«labels_rel_refl» «wordConvs».«get_code_labels_def» «wordConvs».«good_handlers_def» «data_to_word_assign_commonProof».«IMP_LESS_MustTerminate_limit» «data_to_word_assign_commonProof».«TWO_LESS_MustTerminate_limit» «data_to_word_assign_commonProof».«opt_map_plus_zero_id» «data_to_word_assign_commonProof».«state_rel_ignore_safe_for_space» «data_to_word_assign_commonProof».«state_rel_peak_heap_length» «data_to_word_assign_commonProof».«OPTION_MAP2_NONE»
hol4_add_simps «sptree».«domain_def» «sptree».«map_def» «sptree».«size_def» «dropWhile_def» «mapPartial_def» «OPTION_GUARD_def» «OPTION_CHOICE_def» «OPT_MMAP_def» «MAP2_DEF» «SUM_ALL_def» «NULL_DEF» «EVERY_DEF» «EXISTS_DEF»
set_option hol4.v2 true
set_option hol4.v3 true
set_option hol4.v4 true
set_option Elab.async false  -- the commands keep notes about the proof they are in
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace data_to_word_assign_intProof
open HOL
open asm (Arith IDiv Imm NotLess arch_width arch_width_bits arith binop cmp reg_imm word_cmp)
open ast (Asr shift)
open backendProps (option_le smallnum_app)
open backend_common (SmallDiv SmallMod is_smallnum metadata smallnum_op)
open bvlSem (ref)
open closLang (IntOp IsSmallnum LessEq Mult int_op op)
open dataLang (op_requires_names)
open dataSem (cut_env cut_state_opt do_app do_stack limits stack_consumed v)
open data_to_word (Compare1_code Compare1_location Compare_code None ShiftVar SmallDivMod SmallnumDiv SmallnumDivCall SmallnumDivLoop SmallnumDivMod SmallnumDivMod_code SmallnumDivMod_location SmallnumMul SmallnumUnsignedDiv adjust_sets adjust_var assign assign_Smallnum config gc_kind shift_length small_int)
open data_to_word_gcProof (state_rel)
open data_to_word_memoryProof (memory_rel word_cmp_res)
open ffi (ffi_state)
open misc (good_dimindex)
open semanticPrimitives (Rval)
open sptree (fromAList insert lookup toAList union)
open stackLang (store_name)
open wordLang (Assign If Op exp prog)
open wordSem (Loc NotEnoughSpace Result StackFrame Word cut_envs env_to_list evaluate set_vars stack_frame stack_size word_loc)

hol4_add_simps «data_to_word».«arch_size»
hol4_del_simps «NORMEQ_CONV»
hol4_del_simps «lift_disj_eq» «lift_imp_disj»
hol4_del_simps «DIV_NUMERAL_THM»
hol4_del_simps «fromAList_def» «domain_union» «domain_inter» «domain_difference» «domain_map» «sptree».«map_def» «sptree».«lookup_rwts» «sptree».«insert_notEmpty» «sptree».«isEmpty_union»

/- HOL4: is_smallnum aw i ⇔ small_int (arch_width_bits aw) i -/
theorem is_smallnum_small_int (aw : arch_width) (i : Int) :
    is_smallnum aw i = small_int (arch_width_bits aw) i := by
  hol4 ⟨⟩ (simp_ [is_smallnum_def, small_int_def])

/- HOL4: good_dimindex (:α) ⇒ (w ⇄ (dimindex (:α) − 1) && 3w = 0w ⇔ ¬w ' 0 ∧ ¬word_msb w) -/
theorem smallnum_ror_test {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → (word_and (word_ror w (dimindex α - 1)) (n2w 3) = n2w 0) = (¬fcp_index w 0 ∧ ¬word_msb w) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ (word_msb (Smallnum i) ⇔ i < 0) -/
theorem smallnum_msb {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      word_msb (data_to_word_memoryProof.Smallnum i : word α) = (i < int_of_num 0) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_vars [ra; rb] s = SOME [Word (Smallnum i); Word (Smallnum j)] ⇒
  inst (Arith (IDiv rq rr ra rb)) s = SOME (set_var rq (Word (i2w (i quot j))) (set_var rr (Word (Smallnum (i rem j))) s)) -/
theorem inst_IDiv_Smallnum {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (ra : Nat) (rb : Nat) (s : wordSem.state α γ ffi) (rq : Nat) (rr : Nat) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_vars [ra, rb] s =
                some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] →
      wordSem.inst (Arith (IDiv rq rr ra rb)) s =
        some
          (wordSem.set_var rq (Word (i2w (int_quot i j)))
            (wordSem.set_var rr (Word (data_to_word_memoryProof.Smallnum (int_rem i j))) s)) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_var (adjust_var v1) s = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) s = SOME (Word (Smallnum j)) ⇒
  (let
     r = i rem j;
     t = set_var 1 (Word (i2w (i quot j))) (set_var 3 (Word (Smallnum r)) s);
     tx = set_var 5 (Word (Smallnum r ⊕ Smallnum j)) t
   in
     evaluate (SmallDivMod is_mod v1 v2,s) =
     (NONE,if r = 0 then t else if r < 0 ⇎ j < 0 then if is_mod then set_var 3 (Word (Smallnum (i % j))) tx else set_var 1 (Word (i2w (i / j))) tx else tx)) -/
theorem evaluate_SmallDivMod {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (v1 : Nat) (s : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_var (adjust_var v1) s = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) s = some (Word (data_to_word_memoryProof.Smallnum j)) →
      let r := int_rem i j;
      let t :=
        wordSem.set_var 1 (Word (i2w (int_quot i j))) (wordSem.set_var 3 (Word (data_to_word_memoryProof.Smallnum r)) s);
      let tx :=
        wordSem.set_var 5 (Word (word_xor (data_to_word_memoryProof.Smallnum r) (data_to_word_memoryProof.Smallnum j))) t;
      evaluate (SmallDivMod is_mod v1 v2, s) =
        (none,
          if r = int_of_num 0 then t
          else
            if ¬(r < int_of_num 0) = (j < int_of_num 0) then
              if is_mod then wordSem.set_var 3 (Word (data_to_word_memoryProof.Smallnum (int_mod i j))) tx
              else wordSem.set_var 1 (Word (i2w (int_div i j))) tx
            else tx) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_var (adjust_var v1) s = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) s = SOME (Word (Smallnum j)) ⇒
  (let
     r = i rem j;
     locals = if r = 0 then s.locals else insert 5 (Word (Smallnum r ⊕ Smallnum j)) s.locals
   in
     evaluate (SmallDivMod is_mod v1 v2,s) =
     (NONE,s with locals := insert 1 (Word (i2w (if is_mod then i quot j else i / j))) (insert 3 (Word (Smallnum (if is_mod then i % j else i rem j))) locals))) -/
theorem evaluate_SmallDivMod_results {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (v1 : Nat) (s : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_var (adjust_var v1) s = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) s = some (Word (data_to_word_memoryProof.Smallnum j)) →
      let r := int_rem i j;
      let locals :=
        if r = int_of_num 0 then wordSem.state.locals s
        else
          sptree.insert 5 (Word (word_xor (data_to_word_memoryProof.Smallnum r) (data_to_word_memoryProof.Smallnum j)))
            (wordSem.state.locals s);
      evaluate (SmallDivMod is_mod v1 v2, s) =
        (none,
          { s with
            locals :=
              sptree.insert 1 (Word (i2w (if is_mod then int_quot i j else int_div i j)))
                (sptree.insert 3 (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_rem i j)))
                  locals) }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ n < dimword (:α) ∧ d < dimword (:α) ∧ 2 * r + n DIV 2 ** (dimindex (:α) − 1) < dimword (:α) ∧ get_var 1 t = SOME (Word (n2w q)) ∧
  get_var 3 t = SOME (Word (n2w r)) ∧ get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
  (let
     trial = 2 * r + n DIV 2 ** (dimindex (:α) − 1)
   in
     evaluate (SmallnumDivLoop (dimindex (:α)) (SUC k),t) =
     evaluate
       (SmallnumDivLoop (dimindex (:α)) k,
        t with
        locals :=
          insert 1 (Word (n2w (2 * q + if trial < d then 0 else 1)))
            (insert 3 (Word (n2w (if trial < d then trial else trial − d))) (insert 5 (Word (n2w (2 * n))) t.locals)))) -/
theorem evaluate_SmallnumDivLoop_step {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (n : Nat) (d : Nat) (r : Nat) (t : wordSem.state α γ ffi) (q : Nat) (k : Nat) :
    good_dimindex α ∧
        n < dimword α ∧
          d < dimword α ∧
            2 * r + n / 2 ^ (dimindex α - 1) < dimword α ∧
              wordSem.get_var 1 t = some (Word (n2w q)) ∧
                wordSem.get_var 3 t = some (Word (n2w r)) ∧
                  wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      let trial := 2 * r + n / 2 ^ (dimindex α - 1);
      evaluate (SmallnumDivLoop (dimindex α) (Nat.succ k), t) =
        evaluate
          (SmallnumDivLoop (dimindex α) k,
            { t with
              locals :=
                sptree.insert 1 (Word (n2w (2 * q + if trial < d then 0 else 1)))
                  (sptree.insert 3 (Word (n2w (if trial < d then trial else trial - d)))
                    (sptree.insert 5 (Word (n2w (2 * n))) (wordSem.state.locals t))) }) := by
  replayed

/- HOL4: ∀k q r n d t.
    good_dimindex (:α) ∧ k ≤ dimindex (:α) ∧ n < dimword (:α) ∧ 0 < d ∧ d < dimword (:α) ∧ r < d ∧ r * 2 ** k + n DIV 2 ** (dimindex (:α) − k) < dimword (:α) ∧
    get_var 1 t = SOME (Word (n2w q)) ∧ get_var 3 t = SOME (Word (n2w r)) ∧ get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
    (let
       total = r * 2 ** k + n DIV 2 ** (dimindex (:α) − k)
     in
       ∃locals.
         evaluate (SmallnumDivLoop (dimindex (:α)) k,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (n2w (q * 2 ** k + total DIV d))) ∧
         lookup 3 locals = SOME (Word (n2w (total MOD d))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals) -/
theorem evaluate_SmallnumDivLoop {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (k : Nat) (q : Nat) (r : Nat) (n : Nat) (d : Nat) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        k ≤ dimindex α ∧
          n < dimword α ∧
            0 < d ∧
              d < dimword α ∧
                r < d ∧
                  r * 2 ^ k + n / 2 ^ (dimindex α - k) < dimword α ∧
                    wordSem.get_var 1 t = some (Word (n2w q)) ∧
                      wordSem.get_var 3 t = some (Word (n2w r)) ∧
                        wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      let total := r * 2 ^ k + n / 2 ^ (dimindex α - k);
      ∃ locals,
        evaluate (SmallnumDivLoop (dimindex α) k, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (n2w (q * 2 ^ k + total / d))) ∧
            lookup 3 locals = some (Word (n2w (total % d))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ n < dimword (:α) DIV 2 ∧ 0 < d ∧ d < dimword (:α) DIV 2 ∧
  get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
  ∃locals.
    evaluate (SmallnumUnsignedDiv c,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (n2w (n DIV d))) ∧
    lookup 3 locals = SOME (Word (n2w (n MOD d))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumUnsignedDiv {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (n : Nat) (d : Nat) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          n < dimword α / 2 ∧
            0 < d ∧
              d < dimword α / 2 ∧ wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      ∃ locals,
        evaluate (SmallnumUnsignedDiv c, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (n2w (n / d))) ∧
            lookup 3 locals = some (Word (n2w (n % d))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed
hol4_add_simps «integer_word».«i2w_pos» «integer_word».«i2w_w2i» «i2w_neg» «i2w_sub1» «data_to_word_memoryProof».«compiler_all_ones_i2w» «data_to_word».«get_lowerbits_def» «data_to_word».«make_ptr_def» «data_to_word».«make_cons_ptr_def»

/- HOL4: evaluate (p,t) = (NONE,s) ⇒ ∀q. evaluate (Seq p q,t) = evaluate (q,s) -/
theorem evaluate_Seq_NONE {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (p : prog) (t : wordSem.state α γ ffi) (s : wordSem.state α γ ffi) :
    evaluate (p, t) = (none, s) → ∀ (q : prog), evaluate (wordLang.Seq p q, t) = evaluate (q, s) := by
  hol4 ⟨⟩ (strip_tac
  \\ gen_tac
  \\ simp_ [Once wordSem.evaluate_def])

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ get_var in_reg t = SOME (Word (Smallnum i)) ⇒
  evaluate
    (If Less in_reg (Imm 0) (Assign out_reg (Op Sub [FALSE_CONST; ShiftVar (dimindex (:α)) Asr in_reg 1]))
       (Assign out_reg (ShiftVar (dimindex (:α)) Asr in_reg 1)),t) = (NONE,t with locals := insert out_reg (Word (n2w (Num (ABS i)))) t.locals) -/
theorem evaluate_SmallnumAbs {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (in_reg : Nat) (t : wordSem.state α γ ffi) (out_reg : Nat) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧ wordSem.get_var in_reg t = some (Word (data_to_word_memoryProof.Smallnum i)) →
      evaluate
          (If asm.Less in_reg (Imm (int_of_num 0))
              (Assign out_reg (Op asm.Sub [wordLang.Const (int_of_num 0), ShiftVar (dimindex α) Asr in_reg 1]))
              (Assign out_reg (ShiftVar (dimindex α) Asr in_reg 1)),
            t) =
        (none, { t with locals := sptree.insert out_reg (Word (n2w (Num (ABS i)))) (wordSem.state.locals t) }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var 2 t = SOME (Word (Smallnum i)) ∧ get_var 4 t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumDivMod c,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (Smallnum (i / j))) ∧
    lookup 3 locals = SOME (Word (Smallnum (i % j))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumDivMod {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              ¬j = int_of_num 0 ∧
                wordSem.get_var 2 t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                  wordSem.get_var 4 t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumDivMod c, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (data_to_word_memoryProof.Smallnum (int_div i j))) ∧
            lookup 3 locals = some (Word (data_to_word_memoryProof.Smallnum (int_mod i j))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ ¬c.has_idiv ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var 0 t = SOME (Loc secn l) ∧ get_var 2 t = SOME (Word (Smallnum i)) ∧ get_var 4 t = SOME (Word (Smallnum j)) ⇒
  evaluate (SmallnumDivMod_code c,t) =
  (SOME (Result (Loc secn l) [Word (Smallnum (i / j)); Word (Smallnum (i % j))]),t with <|locals := LN; locals_size := SOME 0|>) -/
theorem evaluate_SmallnumDivMod_code {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (t : wordSem.state α γ ffi) (secn : Nat) (l : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  wordSem.get_var 0 t = some (Loc secn l) ∧
                    wordSem.get_var 2 t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                      wordSem.get_var 4 t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      evaluate (SmallnumDivMod_code c, t) =
        (some
            (Result (Loc secn l)
              [Word (data_to_word_memoryProof.Smallnum (int_div i j)),
                Word (data_to_word_memoryProof.Smallnum (int_mod i j))]),
          { t with locals := LN, locals_size := some 0 }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ ¬c.has_idiv ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧
  j ≠ 0 ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  lookup SmallnumDivMod_location t.code = SOME (3,SmallnumDivMod_code c,md) ∧ cut_envs (adjust_sets names) t.locals = SOME (env1,env2) ∧
  env_to_list env2 t.permute = (saved_locals,next_permute) ⇒
  (let
     saved_stack = StackFrame t.locals_size (toAList env1) saved_locals NONE::t.stack;
     restored =
       t with
       <|locals := union (fromAList saved_locals) (fromAList (toAList env1)); permute := next_permute;
         stack_max :=
           OPTION_MAP2 MAX (OPTION_MAP2 MAX t.stack_max (stack_size saved_stack))
             (OPTION_MAP2 $+ (stack_size saved_stack) (lookup SmallnumDivMod_location t.stack_size))|>;
     results = [Word (Smallnum (i / j)); Word (Smallnum (i % j))]
   in
     evaluate (SmallnumDivCall is_mod secn l dest (SOME names) v1 v2,t) =
     (NONE,set_var (adjust_var dest) (Word (Smallnum (if is_mod then i % j else i / j))) (set_vars [1; 3] results restored))) -/
theorem evaluate_SmallnumDivCall {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (t : wordSem.state α γ ffi) (i : Int) (j : Int) (v1 : Nat) (v2 : Nat) (md : metadata) (names : spt Unit) (env1 : spt (word_loc α)) (env2 : spt (word_loc α)) (saved_locals : List (Nat × word_loc α)) (next_permute : Nat → Nat → Nat) (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
            ¬wordSem.state.termdep t = 0 ∧
              small_int (dimindex α) i ∧
                small_int (dimindex α) j ∧
                  ¬j = int_of_num 0 ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      lookup SmallnumDivMod_location (wordSem.state.code t) = some (3, SmallnumDivMod_code c, md) ∧
                        cut_envs (adjust_sets names) (wordSem.state.locals t) = some (env1, env2) ∧
                          env_to_list env2 (wordSem.state.permute t) = (saved_locals, next_permute) →
      let saved_stack :=
        StackFrame (wordSem.state.locals_size t) (toAList env1) saved_locals none :: wordSem.state.stack t;
      let restored :=
        { t with
          locals := union (fromAList saved_locals) (fromAList (toAList env1)),
          stack_max :=
            OPTION_MAP2 MAX (OPTION_MAP2 MAX (wordSem.state.stack_max t) (stack_size saved_stack))
              (OPTION_MAP2 HAdd.hAdd (stack_size saved_stack)
                (lookup SmallnumDivMod_location (wordSem.state.stack_size t))),
          permute := next_permute };
      let results :=
        [Word (data_to_word_memoryProof.Smallnum (int_div i j)), Word (data_to_word_memoryProof.Smallnum (int_mod i j))];
      evaluate (SmallnumDivCall is_mod secn l dest (some names) v1 v2, t) =
        (none,
          wordSem.set_var (adjust_var dest)
            (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_div i j)))
            (set_vars [1, 3] results restored)) := by
  replayed

/- HOL4: c.has_idiv ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧ get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumDiv c is_mod secn l dest names v1 v2,t) = (NONE,t with locals := locals) ∧
    lookup (adjust_var dest) locals = SOME (Word (Smallnum (if is_mod then i % j else i / j))) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumDiv {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) :
    data_to_word.recordtype.config.seldef.has_idiv c ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                    wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumDiv c is_mod secn l dest names v1 v2, t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals =
              some (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_div i j))) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧
  get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧ get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumMul c dest v1 v2,t) = (NONE,t with locals := locals) ∧ lookup (adjust_var dest) locals = SOME (Word (Smallnum (i * j))) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumMul {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (dest : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumMul c dest v1 v2, t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals = some (Word (data_to_word_memoryProof.Smallnum (i * j))) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: (smallop = SmallDiv ∨ smallop = SmallMod ⇒ c.has_idiv) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧
  small_int (dimindex (:α)) j ∧ smallnum_app smallop i j = SOME result ∧ get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (FST (assign_Smallnum c secn smallop l dest names v1 v2),t) = (NONE,t with locals := locals) ∧
    lookup (adjust_var dest) locals = SOME (Word (case result of INL n => Smallnum n | INR T => 2w | INR F => 0w)) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_assign_Smallnum {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (smallop : smallnum_op) (c : config) (i : Int) (j : Int) (result : Int ⊕ Prop) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) :
    (smallop = SmallDiv ∨ smallop = SmallMod → data_to_word.recordtype.config.seldef.has_idiv c) ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                smallnum_app smallop i j = some result ∧
                  wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                    wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (Prod.fst (assign_Smallnum c secn smallop l dest names v1 v2), t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals =
              some
                (Word
                  (match result with
                  | .inl n => data_to_word_memoryProof.Smallnum n
                  | .inr v1 => if v1 then n2w 2 else n2w 0)) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed_by_kernel
hol4_add_simps «arch_bytes_word»

/- HOL4: op = IntOp (IsSmallnum allow_neg) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_IsSmallnum {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (allow_neg : Prop) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp (IsSmallnum allow_neg) →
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

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ ¬c.has_idiv ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  small_int (dimindex (:α)) (if is_mod then i % j else i / j) ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  cut_env names s.locals = SOME retained_locals ∧ stack_consumed s.stack_frame_sizes s.limits op vs = lookup SmallnumDivMod_location s.stack_frame_sizes ⇒
  ∃r. evaluate (SmallnumDivCall is_mod secn l dest (SOME names) v1 v2,t) = (NONE,r) ∧
      state_rel c l1 l2 (set_var dest (Number (if is_mod then i % j else i / j)) (do_stack op vs (s with locals := retained_locals))) r NONE locs -/
theorem SmallnumDivCall_state_rel {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (j : Int) (is_mod : Prop) (v1 : Nat) (v2 : Nat) (names : spt Unit) (retained_locals : spt v) (op : closLang.op) (vs : List v) (secn : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
          ¬wordSem.state.termdep t = 0 ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  small_int (dimindex α) (if is_mod then int_mod i j else int_div i j) ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      cut_env names (dataSem.state.locals s) = some retained_locals ∧
                        stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) op vs =
                          lookup SmallnumDivMod_location (dataSem.state.stack_frame_sizes s) →
      ∃ r,
        evaluate (SmallnumDivCall is_mod secn l dest (some names) v1 v2, t) = (none, r) ∧
          state_rel c l1 l2
            (dataSem.set_var dest (v.Number (if is_mod then int_mod i j else int_div i j))
              (do_stack op vs { s with locals := retained_locals }))
            r none locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ k = (if is_mod then i % j else i / j) ∧
  small_int (dimindex (:α)) k ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  cut_env names s.locals = SOME retained_locals ∧ stack_consumed s.stack_frame_sizes s.limits op vs = lookup SmallnumDivMod_location s.stack_frame_sizes ⇒
  ∃r. evaluate (SmallnumDiv c is_mod secn l dest (SOME names) v1 v2,t) = (NONE,r) ∧
      state_rel c l1 l2 (set_var dest (Number k) (do_stack op vs (s with locals := retained_locals))) r NONE locs -/
theorem SmallnumDiv_state_rel {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (j : Int) (k : Int) (is_mod : Prop) (v1 : Nat) (v2 : Nat) (names : spt Unit) (retained_locals : spt v) (op : closLang.op) (vs : List v) (secn : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬wordSem.state.termdep t = 0 ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              ¬j = int_of_num 0 ∧
                (k = if is_mod then int_mod i j else int_div i j) ∧
                  small_int (dimindex α) k ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      cut_env names (dataSem.state.locals s) = some retained_locals ∧
                        stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) op vs =
                          lookup SmallnumDivMod_location (dataSem.state.stack_frame_sizes s) →
      ∃ r,
        evaluate (SmallnumDiv c is_mod secn l dest (some names) v1 v2, t) = (none, r) ∧
          state_rel c l1 l2 (dataSem.set_var dest (v.Number k) (do_stack op vs { s with locals := retained_locals })) r
            none locs := by
  replayed

/- HOL4: (∃smallop. op = IntOp (Smallnum smallop)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Smallnum {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ smallop, op = IntOp (closLang.Smallnum smallop)) →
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
hol4_add_simps «i2w_int_or» «i2w_mod_pow2» «compiler_ptr_bits_i2w»
hol4_add_simps «arch_width_eq32» «arch_bytes_scaled_word»
hol4_add_simps «compiler_tag_mask_i2w»

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,Word w)::vars) ∧ word_bit 0 w ∧ good_dimindex (:α) ⇒
  ¬small_int (dimindex (:α)) i -/
theorem memory_rel_small_int {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (w : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i, Word w) :: vars) ∧ word_bit 0 w ∧ good_dimindex α →
      ¬small_int (dimindex α) i := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 + i2) ⇒ Smallnum i1 + Smallnum i2 = Smallnum (i1 + i2) -/
theorem small_int_Smallnum_add {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 + i2) →
      (word_add (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        data_to_word_memoryProof.Smallnum (i1 + i2) := by
  hol4 ⟨⟩ (rw_ [Smallnum_i2w, good_dimindex_def, small_int_def, integer_word.word_i2w_add, integer.INT_LDISTRIB])

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ INT_MIN (:α) ≤ 2 * i ∧ 2 * i ≤ INT_MAX (:α) -/
theorem small_int_INT_MIN_MAX {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      integer_word.INT_MIN α ≤ int_of_num 2 * i ∧ int_of_num 2 * i ≤ integer_word.INT_MAX α := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 + i2) ∧ small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  w2i (Smallnum i1 + Smallnum i2) = w2i (Smallnum i1) + w2i (Smallnum i2) -/
theorem small_int_w2i_Smallnum_add {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 + i2) ∧ small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      w2i (word_add (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        w2i (data_to_word_memoryProof.Smallnum i1 : word α) + w2i (data_to_word_memoryProof.Smallnum i2 : word α) := by
  replayed

/- HOL4: state_rel c l1 l2 s t xs locs ⇒ (s.limits.arch_64_bit ⇔ dimindex (:α) = 64) -/
theorem state_rel_IMP_arch_64_bit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (xs : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t xs locs → limits.arch_64_bit (dataSem.state.limits s) = (dimindex α = 64) := by
  hol4 ⟨⟩ (fs [data_to_word_gcProof.state_rel_def, limits_inv_def])

/- HOL4: op = IntOp Add ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Add {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Add →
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

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 − i2) ∧ small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  w2i (Smallnum i1 − Smallnum i2) = w2i (Smallnum i1) − w2i (Smallnum i2) -/
theorem small_int_w2i_Smallnum_sub {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 - i2) ∧ small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      w2i (word_sub (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        w2i (data_to_word_memoryProof.Smallnum i1 : word α) - w2i (data_to_word_memoryProof.Smallnum i2 : word α) := by
  replayed

/- HOL4: ∀w1 w2. ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 ⇒ ¬word_bit 0 (w1 + -1w * w2) -/
theorem word_bit_0_sub_lemma {α : Type} [Nonempty α] (w1 : word α) (w2 : word α) :
    ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 → ¬word_bit 0 (word_add w1 (word_mul (word_2comp (n2w 1)) w2)) := by
  replayed

/- HOL4: op = IntOp Sub ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Sub {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Sub →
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

/- HOL4: 4 * j DIV 2 = 2 * j -/
theorem quad_times_div_half_double (j : Nat) : 4 * j / 2 = 2 * j := by
  hol4 ⟨⟩ (once_rewrite_tac [MULT_COMM]
  \\ hol_have (j * 4 = (j * 2) * 2) by_ decide_tac
  \\ simp_ []
  \\ fs [MULT_DIV])

/- HOL4: ∀w w'. w2n w * w2n w' < (dimword (:α))² -/
theorem w2n_mul_less {α : Type} [Nonempty α] (w : word α) (w' : word α) : w2n w * w2n w' < dimword α ^ 2 := by
  replayed

/- HOL4: op = IntOp Mult ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Mult {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp Mult →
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

/- HOL4: word_bit 0 (w1 ⋙ (dimindex (:α) − 1)) ⇔ word_msb w1 -/
theorem word_bit_lsr_dimindex_1 {α : Type} [Nonempty α] (w1 : word α) :
    word_bit 0 (word_lsr w1 (dimindex α - 1)) = word_msb w1 := by
  hol4 ⟨⟩ (fs [word_bit_def, word_lsr_def, fcp.FCP_BETA, word_msb_def])

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var a1 s.locals = SOME (Number i1) ∧ lookup (adjust_var a1) t.locals = SOME v1 ⇒
  ∃w1.
    v1 = Word w1 ∧ (¬word_bit 0 w1 ⇔ small_int (dimindex (:α)) i1) ∧
    (¬word_msb w1 ∧ ¬word_bit 0 w1 ⇒ 0 ≤ i1 ∧ w1 = n2w (2 * Num i1)) -/
theorem state_rel_Number_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (a1 : Nat) (i1 : Int) (v1 : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var a1 (dataSem.state.locals s) = some (v.Number i1) ∧
          lookup (adjust_var a1) (wordSem.state.locals t) = some v1 →
      ∃ w1,
        v1 = Word w1 ∧
          (¬word_bit 0 w1) = small_int (dimindex α) i1 ∧
            (¬word_msb w1 ∧ ¬word_bit 0 w1 → int_of_num 0 ≤ i1 ∧ w1 = n2w (2 * Num i1)) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var v s.locals = SOME (Number i) ∧ lookup (adjust_var v) t.locals = SOME value ∧ small_int (dimindex (:α)) i ⇒
  value = Word (Smallnum i) -/
theorem state_rel_Number_Smallnum {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (v : Nat) (i : Int) (value : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var v (dataSem.state.locals s) = some (dataSem.v.Number i) ∧
          lookup (adjust_var v) (wordSem.state.locals t) = some value ∧ small_int (dimindex α) i →
      value = Word (data_to_word_memoryProof.Smallnum i) := by
  hol4 ⟨⟩ (fs [state_rel_thm]
  \\ rw_ []
  \\ fs [GSYM APPEND_ASSOC, APPEND]
  \\ drule memory_rel_get_var_IMP
  \\ disch_then (qspecl_then [v] mp_tac)
  \\ fs [get_var_def, wordSem.get_var_def]
  \\ rw_ []
  \\ drule_all memory_rel_Number_IMP
  \\ simp_ [])

/- HOL4: get_var 1 s = SOME (Word w) ⇒
  evaluate (if native then If Less 1 (Imm 0) negative positive else negative,s) = evaluate (if native ∧ ¬word_msb w then positive else negative,s) -/
theorem evaluate_If_Less_0 {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (s : wordSem.state α γ ffi) (w : word α) (native : Prop) (negative : prog) (positive : prog) :
    wordSem.get_var 1 s = some (Word w) →
      evaluate (if native then If asm.Less 1 (Imm (int_of_num 0)) negative positive else negative, s) =
        evaluate (if native ∧ ¬word_msb w then positive else negative, s) := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on native
  \\ simp_ [Once wordSem.evaluate_def, wordSem.get_var_imm_def, asm.word_cmp_def, GSYM word_msb_neg]
  \\ Cases_on (word_msb w)
  \\ simp_ [])

/- HOL4: op = IntOp Div ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Div {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Div →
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

/- HOL4: op = IntOp Mod ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Mod {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Mod →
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

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word v1)::(Number i2,Word v2)::vars) ∧ dm = t.mdomain ∧ m = t.memory ∧
  st = t.store ∧ (¬word_bit 0 v1 ⇒ word_bit 0 v2) ∧ shift_length c < dimindex (:α) ∧
  (∃md. lookup Compare1_location t.code = SOME (4,Compare1_code c,md)) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
  get_var 2 t = SOME (Word v1) ∧ get_var 4 t = SOME (Word v2) ∧ dimword (:α) < t.clock ∧ c.len_size ≠ 0 ∧
  c.len_size < dimindex (:α) ∧ good_dimindex (:α) ⇒
  ∃ck smx.
    evaluate (Compare_code c,t) =
    (SOME (Result (Loc l1 l2) [Word (word_cmp_res i1 i2)]),
     t with <|clock := ck; locals := LN; locals_size := SOME 0; stack_max := smx|>) ∧
    option_le smx
      (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (lookup Compare1_location t.stack_size))) -/
theorem Compare_code_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (v1 : word α) (i2 : Int) (v2 : word α) (vars : List (v × word_loc α)) (t : wordSem.state α γ ffi) (l1 : Nat) (l2 : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word v1) :: (v.Number i2, Word v2) :: vars) ∧
        dm = wordSem.state.mdomain t ∧
          m = wordSem.state.memory t ∧
            st = wordSem.state.store t ∧
              (¬word_bit 0 v1 → word_bit 0 v2) ∧
                shift_length c < dimindex α ∧
                  (∃ md, lookup Compare1_location (wordSem.state.code t) = some (4, Compare1_code c, md)) ∧
                    wordSem.get_var 0 t = some (Loc l1 l2) ∧
                      wordSem.get_var 2 t = some (Word v1) ∧
                        wordSem.get_var 4 t = some (Word v2) ∧
                          dimword α < wordSem.state.clock t ∧
                            ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
                              data_to_word.recordtype.config.seldef.len_size c < dimindex α ∧ good_dimindex α →
      ∃ ck smx,
        evaluate (Compare_code c, t) =
            (some (Result (Loc l1 l2) [Word (word_cmp_res i1 i2)]),
              { t with locals := LN, locals_size := some 0, stack_max := smx, clock := ck }) ∧
          option_le smx
            (OPTION_MAP2 MAX (wordSem.state.stack_max t)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                (lookup Compare1_location (wordSem.state.stack_size t)))) := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (word_cmp NotLess 1w (word_cmp_res i i') ⇔ i ≤ i') -/
theorem word_cmp_NotLess_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → word_cmp NotLess (n2w 1 : word α) (word_cmp_res i i') = (i ≤ i') := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (¬word_cmp NotLess 1w (word_cmp_res i i') ⇔ i' < i) -/
theorem word_cmp_not_NotLess_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → (¬word_cmp NotLess (n2w 1 : word α) (word_cmp_res i i')) = (i' < i) := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (¬word_cmp Less (word_cmp_res i i') 1w ⇔ i' ≤ i) -/
theorem not_word_cmp_Less_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → (¬word_cmp asm.Less (word_cmp_res i i' : word α) (n2w 1)) = (i' ≤ i) := by
  replayed

/- HOL4: op = IntOp Less ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Less {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp closLang.Less →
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

/- HOL4: op = IntOp LessEq ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LessEq {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp LessEq →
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

/- HOL4: (∃i. op = IntOp (Const i)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Const {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ i, op = IntOp (closLang.Const i)) →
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

/- HOL4: op = IntOp Add ∨ (∃i. op = IntOp (Const i)) ∨ op = IntOp Div ∨ op = IntOp (IsSmallnum allow_neg) ∨ op = IntOp Less ∨ op = IntOp LessEq ∨ op = IntOp Mod ∨
  op = IntOp Mult ∨ (∃smallop. op = IntOp (Smallnum smallop)) ∨ op = IntOp Sub ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (allow_neg : Prop) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Add ∨
        (∃ i, op = IntOp (closLang.Const i)) ∨
          op = IntOp int_op.Div ∨
            op = IntOp (IsSmallnum allow_neg) ∨
              op = IntOp closLang.Less ∨
                op = IntOp LessEq ∨
                  op = IntOp int_op.Mod ∨
                    op = IntOp Mult ∨ (∃ smallop, op = IntOp (closLang.Smallnum smallop)) ∨ op = IntOp int_op.Sub →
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

/- HOL4: (∃i. op = IntOp i) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_IntOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ i, op = IntOp i) →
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

end data_to_word_assign_intProof
