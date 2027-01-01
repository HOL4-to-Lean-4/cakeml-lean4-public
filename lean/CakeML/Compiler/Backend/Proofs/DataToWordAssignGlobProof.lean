import CakeML.Prelude.M19Library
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
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Replay.DataToWordAssignGlobProofs0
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

namespace data_to_word_assign_globProof
open HOL
open asm (arch_bytes arch_width arch_width_bits)
open backendProps (option_le)
open closLang (GlobOp Global GlobalsPtr SetGlobal SetGlobalsPtr glob_op op)
open dataLang (op_requires_names)
open dataSem (cut_state_opt do_app get_vars set_var v)
open data_to_word (None assign config gc_kind)
open data_to_word_gcProof (state_rel)
open ffi (ffi_state)
open semanticPrimitives (Rval)
open wordLang (prog)
open wordSem (NotEnoughSpace evaluate word_loc)

hol4_add_simps «data_to_word».«arch_size»
hol4_del_simps «NORMEQ_CONV»
hol4_del_simps «lift_disj_eq» «lift_imp_disj»
hol4_del_simps «DIV_NUMERAL_THM»
hol4_del_simps «fromAList_def» «domain_union» «domain_inter» «domain_difference» «domain_map» «sptree».«map_def» «sptree».«lookup_rwts» «sptree».«insert_notEmpty» «sptree».«isEmpty_union»
hol4_add_simps «integer_word».«i2w_pos» «integer_word».«i2w_w2i» «i2w_neg» «i2w_sub1» «data_to_word_memoryProof».«compiler_all_ones_i2w» «data_to_word».«get_lowerbits_def» «data_to_word».«make_ptr_def» «data_to_word».«make_cons_ptr_def»
hol4_add_simps «arch_bytes_word»
hol4_add_simps «i2w_int_or» «i2w_mod_pow2» «compiler_ptr_bits_i2w»
hol4_add_simps «arch_width_eq32» «arch_bytes_scaled_word»
hol4_add_simps «compiler_tag_mask_i2w»
hol4_add_simps «compiler_Smallnum_i2w»

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒ a + n2w (arch_bytes c.arch_width * (n + 1)) + p = a + p + bytes_in_word + bytes_in_word * n2w n -/
theorem arch_bytes_offset {α : Type} [Nonempty α] (c : config) (a : word α) (n : Nat) (p : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      word_add (word_add a (n2w (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) * (n + 1)))) p =
        word_add (word_add (word_add a p) bytes_in_word) (word_mul bytes_in_word (n2w n)) := by
  replayed

/- HOL4: op = GlobOp GlobalsPtr ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_GlobalsPtr {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = GlobOp GlobalsPtr →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃n. op = GlobOp (Global n)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Global {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ n, op = GlobOp (Global n)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃n. op = GlobOp (SetGlobal n)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_SetGlobal {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ n, op = GlobOp (SetGlobal n)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = GlobOp SetGlobalsPtr ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_SetGlobalsPtr {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = GlobOp SetGlobalsPtr →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  replayed

/- HOL4: (∃n. op = GlobOp (Global n)) ∨ op = GlobOp GlobalsPtr ∨ (∃n. op = GlobOp (SetGlobal n)) ∨ op = GlobOp SetGlobalsPtr ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ n, op = GlobOp (Global n)) ∨
        op = GlobOp GlobalsPtr ∨ (∃ n, op = GlobOp (SetGlobal n)) ∨ op = GlobOp SetGlobalsPtr →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃g. op = GlobOp g) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_GlobOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ g, op = GlobOp g) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  hol4 ⟨⟩ (strip_tac
  \\ strip_tac
  \\ Cases_on (op = GlobOp AllocGlobal)
  >- (fs [do_app_def, do_app_aux_def, do_space_def, data_space.op_space_req_def, dataLang.op_space_reset_def, do_stack_def, stack_consumed_def]
   \\ every_case_tac
   \\ fs [])
  \\ irule imp_assign
  \\ simp_ []
  \\ rpt (first_x_assum irule_at)
  \\ gvs []
  \\ Cases_on g
  \\ gvs [])

end data_to_word_assign_globProof
