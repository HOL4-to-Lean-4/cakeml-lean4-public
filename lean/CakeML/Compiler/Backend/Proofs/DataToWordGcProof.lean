import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Basis.Pure.Mllist
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Gc.CopyingGc
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GenGcPartial
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Gc.GenGc
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcCombined
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Replay.ReplayedByKernel
import CakeML.Replay.DataToWordGcProofs15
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
hol4_ancestors «word_gcFunctions» «gc_shared» «gen_gc_partial» «word_bignumProof» «wordLang» «alignment» «semanticsProps» «set_sep» «While» «wordProps» «finite_map» «int_bitwise» «copying_gc» «dataProps» «data_to_word_memoryProof» «backendProps» «data_to_word» «dataSem» «mllist» «wordSem» «gen_gc» «word_simpProof» «integer_word» «words» «word_bignum» «backend_common» «mc_multiword» «tailrec» «ast» «stackLang» «typeSound» «lprefix_lub» «semantics» «evaluateProps» «evaluate» «asm» «wordConvs» «dataLang» «multiword» «labSem» «gc_combined» «misc» «semanticPrimitives» «word_to_word» «word_depth» «bvlSem» «data_space» «data_live» «data_simp» «mergesort» «sorting» «indexedLists» «toto» «fpSem» «ffi» «machine_ieee» «alist» «word_simp» «mlstring» «sptree» «namespace» «integer» «string» «typeSoundInvariants» «typeSysProps» «weakening» «semanticPrimitivesProps» «namespaceProps» «typeSystem» «primSemEnv» «primTypes» «cmlPtreeConversion» «lexer_fun» «reg_alloc» «closLang» «qualified» «labLang» «targetSem» «bit» «comparison» «relation» «pair» «option» «llist» «rich_list» «pred_set» «list» «container» «combin» «byte» «bag» «bitstring» «arithmetic» «blast» «address» «path» «res_quan» «word_inst» «word_copy» «word_unreach» «word_cse» «word_remove» «word_alloc» «clos_to_bvl» «closSem» «bvl» «tokenUtils» «gram» «ASCIInumbers» «tokens» «location» «ml_monadBase» «state_transformer» «asmProps» «lab_to_target» «balanced_map» «linear_scan» «bvl_jump» «clos_mti» «clos_call» «clos_known» «clos_number» «clos_annotate» «flatLang» «grammar» «asmSem» «lab_filter» «db_vars» «clos_op» «clos_fvs» «clos_letop» «clos_ticks»
hol4_simps «db_vars».«mk_Union_Empty» «db_vars».«has_var_def» «db_vars».«has_var_mk_Union» «db_vars».«has_var_list_mk_Union» «db_vars».«has_var_vars_flatten» «flatLang».«encode_ctor_tag_small» «clos_annotate».«HD_shift» «clos_known».«merge_def» «clos_mti».«compile_nil» «lab_to_target».«compile_shmem_def» «lab_to_target».«sec_ok_light_def» «lab_to_target».«zero_labs_acc_of_def» «asmProps».«upd_pc_simps» «asmProps».«binop_upd_consts» «asmProps».«arith_upd_consts» «asmProps».«fp_upd_consts» «asmProps».«asm_consts» «gram».«isLongModidT_def» «tokenUtils».«isInt_def» «tokenUtils».«isString_def» «tokenUtils».«isAlphaT_def» «tokenUtils».«isSymbolT_def» «tokenUtils».«isAlphaSym_def» «tokenUtils».«isTyvarT_def» «tokenUtils».«isWhitespaceT_def» «tokenUtils».«isCharT_def» «tokenUtils».«isWordT_def» «tokenUtils».«isLongidT_def» «tokenUtils».«destLongidT_def» «tokenUtils».«destLongidT_EQ_SOME» «tokenUtils».«destTyvarPT_def» «tokenUtils».«destLf_def» «tokenUtils».«destTOK_def» «tokenUtils».«destAlphaT_def» «tokenUtils».«destAlphaT_EQ_SOME» «tokenUtils».«destSymbolT_def» «tokenUtils».«destSymbolT_EQ_SOME» «tokenUtils».«destIntT_def» «tokenUtils».«destCharT_def» «tokenUtils».«destStringT_def» «tokenUtils».«destWordT_def» «tokenUtils».«destFFIT_def» «tokenUtils».«destREPLIDT_def» «closSem».«opw_lookup_def» «closSem».«exp_alt_size_def» «closSem».«exp3_alt_size» «closSem».«evaluate_app_NIL» «clos_to_bvl».«partial_app_tag_neq_closure_tag» «clos_to_bvl».«clos_tag_shift_nil_tag» «clos_to_bvl».«clos_tag_shift_cons_tag» «clos_to_bvl».«compile_op_def» «clos_to_bvl».«mk_const_def» «clos_to_bvl».«mk_label_def» «clos_to_bvl».«mk_el_def» «word_alloc».«apply_nummap_key_def» «word_alloc».«apply_colour_exp_def» «word_alloc».«apply_colour_imm_def» «word_alloc».«apply_colour_inst_def» «word_alloc».«apply_colour_def» «labLang».«Section_num_def» «labLang».«Section_lines_def» «labLang».«Section_metadata_def» «lexer_fun».«read_while_EMPTY» «cmlPtreeConversion».«destFFIop_def» «cmlPtreeConversion».«ptree_ModPath_LongidT» «typeSystem».«t_of_def» «typeSystem».«supported_test_def» «typeSystem».«supported_arith_def» «typeSystem».«supported_conversion_def» «namespaceProps».«mk_id_11» «namespaceProps».«id_to_mods_mk_id» «namespaceProps».«id_to_namemods_mk_id» «namespaceProps».«nsLookup_nsEmpty» «namespaceProps».«nsLookupMod_nsEmpty» «namespaceProps».«nsOpen_nil» «namespaceProps».«nsOpen_cons» «namespaceProps».«nsAppend_nsEmpty» «namespaceProps».«alist_to_ns_nil» «namespaceProps».«nsSub_nsEmpty» «namespaceProps».«nsAll_nsEmpty» «namespaceProps».«nsAll2_nsEmpty» «namespaceProps».«nsDom_nsEmpty» «namespaceProps».«nsDomMod_nsEmpty» «namespaceProps».«nsMap_nsEmpty» «namespaceProps».«nsBind_nsEmpty» «namespaceProps».«alist_to_ns_cons» «namespaceProps».«nsAppend_nsBind» «namespaceProps».«nsAppend_alist_to_ns» «namespaceProps».«nsAppend_assoc» «namespaceProps».«nsLookup_nsBind» «namespaceProps».«nsAppend_nsSing» «namespaceProps».«nsLookup_nsSing» «namespaceProps».«nsAll_nsSing» «namespaceProps».«nsAll2_nsSing» «namespaceProps».«nsMap_nsSing» «namespaceProps».«nsLookupMod_nsSing» «namespaceProps».«nsBind_11» «namespaceProps».«nsDom_nsBind» «namespaceProps».«nsDom_nsSing» «namespaceProps».«nsDomMod_nsBind» «namespaceProps».«nsDomMod_nsSing» «namespaceProps».«nsLookupMod_alist_to_ns» «namespaceProps».«alist_to_ns_11» «namespaceProps».«nsDom_alist_to_ns» «namespaceProps».«nsLookup_nsLift_append» «namespaceProps».«nsDom_nsAppend_alist» «namespaceProps».«eALL_T» «namespaceProps».«nsAll_nsLift» «namespaceProps».«nsAll2_nsLift» «namespaceProps».«nsMap_alist_to_ns» «namespaceProps».«nsMap_I» «namespaceProps».«nsDomMod_alist_to_ns» «semanticPrimitivesProps».«with_same_v» «semanticPrimitivesProps».«unchanged_env» «semanticPrimitivesProps».«Boolv_11» «semanticPrimitivesProps».«extend_dec_env_assoc» «semanticPrimitivesProps».«shift_lookup_def» «semanticPrimitivesProps».«do_shift_def» «semanticPrimitivesProps».«do_word_op_def» «semanticPrimitivesProps».«do_word_to_int_def» «semanticPrimitivesProps».«do_word_from_int_def» «semanticPrimitivesProps».«lit_same_type_refl» «semanticPrimitivesProps».«map_error_result_def» «semanticPrimitivesProps».«map_error_result_Rtype_error» «semanticPrimitivesProps».«map_error_result_I» «semanticPrimitivesProps».«map_result_def» «semanticPrimitivesProps».«map_result_Rval» «semanticPrimitivesProps».«map_result_Rerr» «semanticPrimitivesProps».«exc_rel_def» «semanticPrimitivesProps».«exc_rel_raise1» «semanticPrimitivesProps».«exc_rel_raise2» «semanticPrimitivesProps».«exc_rel_type_error1» «semanticPrimitivesProps».«exc_rel_type_error2» «semanticPrimitivesProps».«exc_rel_refl» «semanticPrimitivesProps».«result_rel_def» «semanticPrimitivesProps».«result_rel_Rval» «semanticPrimitivesProps».«result_rel_Rerr1» «semanticPrimitivesProps».«result_rel_Rerr2» «semanticPrimitivesProps».«result_rel_refl» «semanticPrimitivesProps».«every_error_result_def» «semanticPrimitivesProps».«every_result_def» «semanticPrimitivesProps».«map_sv_def» «semanticPrimitivesProps».«dest_Refv_def» «semanticPrimitivesProps».«is_Refv_def» «semanticPrimitivesProps».«sv_every_def» «semanticPrimitivesProps».«sv_rel_def» «semanticPrimitivesProps».«sv_rel_refl» «semanticPrimitivesProps».«store_v_vs_def» «semanticPrimitivesProps».«map_match_def» «semanticPrimitivesProps».«ctors_of_tdef_def» «semanticPrimitivesProps».«ctors_of_dec_def» «semanticPrimitivesProps».«FV_def» «semanticPrimitivesProps».«FV_dec_def» «semanticPrimitivesProps».«nat_to_v_11» «weakening».«weak_ns_mods_refl» «typeSysProps».«unchanged_tenv» «typeSysProps».«union_decls_assoc» «typeSysProps».«union_decls_mods» «typeSysProps».«union_decls_empty» «typeSysProps».«extend_dec_tenv_assoc» «typeSysProps».«tenv_val_ok_nsEmpty» «typeSysProps».«tenv_ctor_ok_nsEmpty» «typeSysProps».«tenv_abbrev_ok_nsEmpty» «typeSysProps».«tenv_ok_empty» «typeSysProps».«tenv_ctor_ok_merge» «typeSysProps».«bind_tvar_rewrites» «typeSysProps».«bind_tvar0» «typeSysProps».«num_tvs_bind_var_list» «typeSysProps».«num_tvs_db_merge» «typeSysProps».«num_tvs_deBruijn_subst_tenvE» «typeSysProps».«type_ds_empty» «typeSysProps».«type_ds_sing» «typeSysProps».«type_prog_empty» «typeSysProps».«type_prog_sing» «typeSysProps».«tenv_names_def» «mlstring».«strlen_def» «mlstring».«strsub_def» «mlstring».«concat_nil» «mlstring».«explode_aux_def» «mlstring».«explode_thm» «mlstring».«explode_implode» «mlstring».«implode_explode» «mlstring».«explode_11» «mlstring».«LENGTH_explode» «mlstring».«strlen_implode» «mlstring».«substring_full» «mlstring».«strcat_assoc» «mlstring».«strcat_nil» «mlstring».«mlstring_common_prefix» «mlstring».«mlstring_common_char_prefix» «mlstring».«mlstring_common_suffix» «mlstring».«explode_strcat» «mlstring».«strlen_strcat» «mlstring».«explode_toString» «mlstring».«strlen_toString» «mlstring».«substring_0» «mlstring».«ALL_DISTINCT_MAP_implode» «mlstring».«ALL_DISTINCT_MAP_explode» «mlstring».«concat_sing» «mlstring».«char_to_word8_def» «mlstring».«word8_to_char_def» «word_simp».«all_names_def» «bvlSem».«do_cmp_def» «bvlSem».«bvl_do_app_Ref» «bvlSem».«bvl_do_app_Cons» «semanticPrimitives».«one_con_check_def» «semanticPrimitives».«dest_Litv_def» «semanticPrimitives».«the_Litv_IntLit_def» «semanticPrimitives».«the_Litv_Word8_def» «semanticPrimitives».«the_Litv_Word64_def» «semanticPrimitives».«the_Litv_Float64_def» «semanticPrimitives».«the_Litv_Char_def» «semanticPrimitives».«the_Boolv_def» «semanticPrimitives».«num_cmp_def» «semanticPrimitives».«int_cmp_def» «semanticPrimitives».«str_cmp_def» «misc».«append_thm» «misc».«SmartAppend_def» «misc».«append_SmartAppend» «misc».«MAP_FST_I_PAIR_MAP» «misc».«MAX_LIST_APPEND» «misc».«MAX_LIST_SNOC» «misc».«max3_def» «misc».«domain_nat_set_from_list» «misc».«find_index_ALL_DISTINCT_EL» «misc».«EVERY2_RC_same» «misc».«I_PERMUTES» «misc».«FUN_FMAP_FAPPLY_FEMPTY_FAPPLY» «misc».«LESS_1» «misc».«num_from_hex_string_num_to_hex_string» «misc».«MAPi_ID» «misc».«OPT_MMAP_SOME» «misc».«CHR_w2n_n2w_ORD_simp» «misc».«n2w_ORD_CHR_w2n_simp» «misc».«FIELDS_NEQ_NIL» «misc».«splitlines_nil» «misc».«splitlines_eq_nil» «misc».«plus_0_I» «misc».«OPTION_MAP_I» «misc».«is_subseq_refl» «misc».«is_subseq_nil» «misc».«EVEN_make_even» «misc».«v2w_32_F» «misc».«v2w_32_T» «misc».«fmap_update_def» «labSem».«is_Label_def» «labSem».«reg_imm_def» «labSem».«arith_upd_def» «labSem».«fp_upd_def» «labSem».«mem_op_def» «labSem».«asm_inst_def» «wordConvs».«labels_rel_refl» «wordConvs».«get_code_labels_def» «wordConvs».«good_handlers_def» «asm».«is_load_def» «evaluate».«list_result_def» «evaluateProps».«no_ptr_eq_def» «evaluateProps».«dest_IO_event_def» «evaluateProps».«io_events_mono_refl» «evaluateProps».«list_result_eq_Rval» «evaluateProps».«list_result_eq_Rerr» «evaluateProps».«result_rel_list_result» «evaluateProps».«evaluate_nil» «evaluateProps».«evaluate_decs_nil» «evaluateProps».«do_eval_NONE» «typeSound».«v_unchanged» «ast».«every_exp_def» «word_simpProof».«evaluate_drop_consts» «wordSem».«is_word_def» «wordSem».«get_word_def» «wordSem».«bad_fun_return_def» «wordSem».«cont_loop_def» «wordSem».«exit_loop_def» «mllist».«sort_MEM» «mllist».«sort_LENGTH» «mllist».«sort_set» «dataSem».«do_cmp_def» «dataSem».«lim_safe_part_def» «dataSem».«lim_safe_def» «dataSem».«do_lim_safe» «dataSem».«install_sfs_def» «dataSem».«set_vars_clock» «data_to_word».«lookup_word_op_def» «backendProps».«SND_pure_co» «backendProps».«FST_pure_co» «backendProps».«option_le_def» «backendProps».«option_le_refl» «backendProps».«option_le_SOME_0» «data_to_word_memoryProof».«ref_ptr_annot_def» «data_to_word_memoryProof».«ThunkBlock_11» «data_to_word_memoryProof».«find_ref_def» «data_to_word_memoryProof».«data_up_to_APPEND» «data_to_word_memoryProof».«isDataElement_lemmas» «data_to_word_memoryProof».«LENGTH_write_bytes» «data_to_word_memoryProof».«small_num_small_int» «data_to_word_memoryProof».«small_int_w2n» «data_to_word_memoryProof».«v_same_type_def» «data_to_word_memoryProof».«v_depth_def» «data_to_word_memoryProof».«elements_list_def» «data_to_word_memoryProof».«bit_pattern_1100» «data_to_word_memoryProof».«LUPDATE_REPLICATE» «data_to_word_memoryProof».«BlockRep_heap_length» «data_to_word_memoryProof».«word_cond_add_def» «dataProps».«OPTION_MAP2_ADD_SOME_0» «dataProps».«OPTION_MAP2_MAX_CANCEL» «dataProps».«OPTION_MAP2_NONE» «dataProps».«the_NONE» «dataProps».«initial_state_simp» «dataProps».«initial_state_with_simp» «dataProps».«lim_safe_eq» «dataProps».«do_stack_const» «dataProps».«Boolv_11» «dataProps».«s_peak_heap» «dataProps».«FUNPOW_dec_clock_code» «dataProps».«set_var_const» «dataProps».«set_vars_const» «dataProps».«set_vars_with_const» «dataProps».«call_env_const» «dataProps».«push_env_const» «dataProps».«with_same_clock» «dataProps».«dec_clock_const» «dataProps».«add_space_const» «dataProps».«get_code_labels_def» «wordProps».«state_const» «wordProps».«PAIR_MAP_EQ_PAIR» «wordProps».«OPTION_CASE_OPTION_MAP» «wordProps».«get_var_with_const» «wordProps».«get_vars_with_const» «wordProps».«set_var_const» «wordProps».«set_var_with_const» «wordProps».«unset_var_const» «wordProps».«unset_var_with_const» «wordProps».«set_vars_const» «wordProps».«set_vars_with_const» «wordProps».«get_store_with_const» «wordProps».«set_store_const» «wordProps».«set_store_with_const» «wordProps».«push_env_const» «wordProps».«push_env_with_const» «wordProps».«pop_env_with_const» «wordProps».«call_env_const» «wordProps».«call_env_with_const» «wordProps».«flush_state_const» «wordProps».«flush_state_with_const» «wordProps».«has_space_with_const» «wordProps».«gc_with_const» «wordProps».«alloc_with_const» «wordProps».«get_fp_var_with_const» «wordProps».«set_fp_var_const» «wordProps».«set_fp_var_with_const» «wordProps».«mem_load_with_const» «wordProps».«mem_store_with_const» «wordProps».«word_exp_with_const» «wordProps».«assign_with_const» «wordProps».«inst_with_const» «wordProps».«jump_exc_with_const» «wordProps».«get_var_imm_with_const» «wordProps».«dec_clock_const» «wordProps».«sh_mem_set_var_with_const» «wordProps».«sh_mem_load_with_const» «wordProps».«sh_mem_load_byte_with_const» «wordProps».«sh_mem_load16_with_const» «wordProps».«sh_mem_load32_with_const» «wordProps».«sh_mem_store_with_const» «wordProps».«sh_mem_store_byte_with_const» «wordProps».«sh_mem_store16_with_const» «wordProps».«sh_mem_store32_with_const» «wordProps».«share_inst_with_const» «wordProps».«cut_state_with_const» «wordProps».«get_var_set_store» «wordProps».«get_var_set_fp_var» «wordProps».«with_locals_same_clock» «wordProps».«epoch_append_not_nil» «wordProps».«epoch_append_SING» «wordProps».«epoch_append_LENGTH» «wordProps».«shift_seq_0» «wordProps».«with_same_compile_oracle» «wordProps».«drop_trace_NIL_epoch» «wordProps».«drop_trace_new_epoch» «wordProps».«ptr_eq_trace_not_nil» «wordProps».«ptr_eq_trace_LENGTH_NOT_0» «wordProps».«trace_agrees_NIL» «wordProps».«ptr_eq_trace_prefix_refl» «wordProps».«ptr_eq_trace_prefix_NIL» «wordProps».«ptr_eq_trace_prefix_NIL_epoch» «wordProps».«ptr_eq_epochs_LENGTH» «wordProps».«inc_clock_0» «wordProps».«inc_clock_inc_clock» «wordProps».«word_cmp_Word_Word» «wordLang».«cutsets_max_def» «word_bignumProof».«array_write_cancel» «word_bignumProof».«reg_write_cancel» «word_bignumProof».«clock_write_simp» «word_bignumProof».«dec_clock_write_simp» «word_bignumProof».«reg_write_simp» «word_bignumProof».«array_write_simp» «word_bignumProof».«delete_vars_simp» «word_bignumProof».«FLOOKUP_DOMSUB» «gen_gc_partial».«has_old_ptr_simp» «gen_gc_partial».«heap_length_to_gen_heap_list» «gen_gc_partial».«el_length_not_zero» «gen_gc_partial».«heap_restrict_NIL» «gen_gc_partial».«to_gen_heap_NIL» «gen_gc_partial».«to_gen_heap_list_NIL» «gen_gc_partial».«f_old_ptrs_finite» «gen_gc_partial».«f_old_ptrs_finite_open» «gen_gc_partial».«isSomeDataElement_to_gen_heap_list» «gen_gc_partial».«heap_length_to_gen_heap_element» «gen_gc_partial».«isSomeDataElement_heap_lookup_heap_expand» «gen_gc_partial».«el_length_to_gen_heap_element» «gc_shared».«heap_length_NIL» «gc_shared».«heap_split_0» «word_gcFunctions».«shift_length_has_fp_ops» «word_gcFunctions».«word_gc_fun_assum_has_fp_ops» «word_gcFunctions».«word_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_has_fp_ops» «word_gcFunctions».«word_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_list_has_fp_ops» «word_gcFunctions».«word_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_roots_has_fp_ops» «word_gcFunctions».«word_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_refs_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_ref_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_full_gc_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_full_has_fp_ops» «word_gcFunctions».«word_gen_gc_has_fp_ops» «word_gcFunctions».«glob_real_has_fp_ops» «word_gcFunctions».«word_gc_fun_has_fp_ops»
hol4_add_simps «sptree».«domain_def» «sptree».«map_def» «sptree».«size_def» «dropWhile_def» «mapPartial_def» «OPTION_GUARD_def» «OPTION_CHOICE_def» «OPT_MMAP_def» «MAP2_DEF» «SUM_ALL_def» «NULL_DEF» «EVERY_DEF» «EXISTS_DEF»
set_option hol4.v2 true
set_option hol4.v3 true
set_option hol4.v4 true
set_option Elab.async false  -- the commands keep notes about the proof they are in
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace Aux.M20Gc
open HOL word_gcFunctions stackLang

theorem lookup_updates {α β : Type} (k : α) (l : List (α × β)) (f : HOL.fmap α β)
    (h : ∀ p ∈ l, p.1 ≠ k) : (HOL.FUPDATE_LIST f l).look k = f.look k := by
  induction l generalizing f with
  | nil => rfl
  | cons p t ih =>
    have e : HOL.FUPDATE_LIST f (p :: t) = HOL.FUPDATE_LIST (HOL.FUPDATE f p) t := rfl
    rw [e, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have : k ≠ p.1 := fun hk => h p List.mem_cons_self hk.symm
    simp [HOL.FUPDATE, this]

theorem fmap_ext {α β : Type} {f g : HOL.fmap α β} (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g
  have := funext h
  simp at this
  subst this; rfl

theorem look_sub {α β : Type} (f : HOL.fmap α β) (k x : α) (h : x ≠ k) :
    (HOL.fdomsub f k).look x = f.look x := by
  have : HOL.COMPL (HOL.INSERT k HOL.EMPTY) x := fun hx => by
    rcases hx with hx | hx
    · exact h hx
    · exact hx
  simp [HOL.fdomsub, HOL.DRESTRICT, this]

theorem look_sub_self {α β : Type} (f : HOL.fmap α β) (k : α) :
    (HOL.fdomsub f k).look k = none := by
  have : ¬ HOL.COMPL (HOL.INSERT k HOL.EMPTY) k := fun hx => hx (Or.inl rfl)
  simp [HOL.fdomsub, HOL.DRESTRICT, this]

theorem app_sub {α β : Type} [Nonempty β] (f : HOL.fmap α β) (k x : α) (h : x ≠ k) :
    HOL.FAPPLY (HOL.fdomsub f k) x = HOL.FAPPLY f x := by
  simp only [HOL.FAPPLY, look_sub f k x h]

theorem restore {α β : Type} [Nonempty β] (s : HOL.fmap α β) (k : α) (l : List (α × β))
    (hk : HOL.FDOM s k) (h : ∀ p ∈ l, p.1 ≠ k) :
    ¬ HOL.FDOM (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) k ∧
    HOL.FUPDATE_LIST s l =
      HOL.FUPDATE (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) (k, HOL.FAPPLY s k) := by
  constructor
  · simp [HOL.FDOM, lookup_updates k l _ h, look_sub_self]
  · apply fmap_ext
    intro x
    by_cases hx : x = k
    · subst hx
      rw [lookup_updates x l s h]
      unfold HOL.FDOM at hk
      cases e : s.look x with
      | none => rw [e] at hk; simp at hk
      | some v => simp [HOL.FUPDATE, HOL.FAPPLY, e]
    · have key : ∀ (l : List (α × β)) (f g : HOL.fmap α β), f.look x = g.look x →
          (HOL.FUPDATE_LIST f l).look x = (HOL.FUPDATE_LIST g l).look x := by
        intro l
        induction l with
        | nil => intro f g e; exact e
        | cons p t ih =>
          intro f g e
          exact ih (HOL.FUPDATE f p) (HOL.FUPDATE g p) (by simp [HOL.FUPDATE, e])
      have : (HOL.FUPDATE (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) (k, HOL.FAPPLY s k)).look x
          = (HOL.FUPDATE_LIST (HOL.fdomsub s k) l).look x := by simp [HOL.FUPDATE, hx]
      rw [this]
      exact key l _ _ (look_sub s k x hx).symm

theorem assum_sub {α : Type} (conf : data_to_word.config)
    (s : HOL.fmap store_name (wordSem.word_loc α)) :
    word_gc_fun_assum conf (HOL.fdomsub s store_name.Handler) = word_gc_fun_assum conf s := by
  have hd : ∀ x : store_name, x ≠ .Handler →
      HOL.FDOM (HOL.fdomsub s store_name.Handler) x = HOL.FDOM s x := by
    intro x hx; simp only [HOL.FDOM, look_sub s _ x hx]
  unfold word_gc_fun_assum
  rw [app_sub s _ .OtherHeap (by simp), app_sub s _ .CurrHeap (by simp),
    app_sub s _ .TriggerGC (by simp), app_sub s _ .HeapLength (by simp),
    app_sub s _ .GenStart (by simp), app_sub s _ .EndOfHeap (by simp),
    app_sub s _ .Globals (by simp)]
  congr 1
  apply propext
  constructor
  · intro h x hx
    have hne : x ≠ .Handler := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    exact hd x hne ▸ h x hx
  · intro h x hx
    have hne : x ≠ .Handler := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    exact (hd x hne).symm ▸ h x hx

theorem partial_sub {α β : Type} (g : List β) (s : HOL.fmap store_name (wordSem.word_loc α)) :
    word_gen_gc_can_do_partial g (HOL.fdomsub s store_name.Handler) =
      word_gen_gc_can_do_partial g s := by
  unfold word_gen_gc_can_do_partial
  rw [app_sub s _ .AllocSize (by simp), app_sub s _ .TriggerGC (by simp),
    app_sub s _ .EndOfHeap (by simp)]

theorem len_roots {α : Type} (conf : data_to_word.config) (roots i pa old m dm) :
    (word_gc_move_roots (α := α) conf (roots,i,pa,old,m,dm)).1.length = roots.length := by
  show (word_gc_move_roots.go conf old dm roots i pa m).1.length = roots.length
  induction roots generalizing i pa m with
  | nil => simp [word_gc_move_roots.go]
  | cons w ws ih => simp [word_gc_move_roots.go, ih]

theorem len_gen {α : Type} (conf : data_to_word.config) (roots i pa ib pb old m dm) :
    (word_gen_gc_move_roots (α := α) conf (roots,i,pa,ib,pb,old,m,dm)).1.length = roots.length := by
  show (word_gen_gc_move_roots.go conf old dm roots i pa ib pb m).1.length = roots.length
  induction roots generalizing i pa ib pb m with
  | nil => simp [word_gen_gc_move_roots.go]
  | cons w ws ih => simp [word_gen_gc_move_roots.go, ih]

theorem len_part {α : Type} (conf : data_to_word.config) (roots i pa old m dm gs rs) :
    (word_gen_gc_partial_move_roots (α := α) conf (roots,i,pa,old,m,dm,gs,rs)).1.length = roots.length := by
  show (word_gen_gc_partial_move_roots.go conf old dm gs rs roots i pa m).1.length = roots.length
  induction roots generalizing i pa m with
  | nil => simp [word_gen_gc_partial_move_roots.go]
  | cons w ws ih => simp [word_gen_gc_partial_move_roots.go, ih]

theorem len_full {α : Type} (conf : data_to_word.config) (roots new old m dm) :
    (word_full_gc (α := α) conf (roots,new,old,m,dm)).1.length = roots.length :=
  len_roots conf roots 0 new old m dm

theorem len_gen_gc {α : Type} (conf : data_to_word.config) (roots curr new len m dm) :
    (word_gen_gc (α := α) conf (roots,curr,new,len,m,dm)).1.length = roots.length :=
  len_gen conf roots _ _ _ _ _ _ _

theorem len_pfull {α : Type} (conf : data_to_word.config) (roots curr new len m dm gs rs) :
    (word_gen_gc_partial_full (α := α) conf (roots,curr,new,len,m,dm,gs,rs)).1.length = roots.length :=
  len_part conf roots _ _ _ _ _ _ _

theorem len_TL {γ δ : Type} (r : List γ) (x : δ) (xs : List δ) (h : r.length = (x :: xs).length) :
    xs.length = (HOL.TL r).length := by
  cases r <;> simp_all [HOL.TL]

/-- Every successful run is an update of the store at names other than the preserved ones,
and also commutes with removing `Handler`. -/
theorem shape {α : Type} (c : data_to_word.config) (xs : List (wordSem.word_loc α)) (m dm)
    (s : HOL.fmap store_name (wordSem.word_loc α)) (ys m1 s1)
    (h : word_gc_fun c (xs,m,dm,s) = some (ys,m1,s1)) :
    ∃ l, s1 = HOL.FUPDATE_LIST s l ∧ HOL.FDOM s1 .Globals ∧
      ∀ p ∈ l, p.1 ≠ .AllocSize ∧ p.1 ≠ .Handler ∧ p.1 ≠ .CodeBuffer ∧ p.1 ≠ .CodeBufferEnd ∧
        p.1 ≠ .BitmapBuffer ∧ p.1 ≠ .BitmapBufferEnd ∧ p.1 ≠ .Temp (HOL.n2w 29) ∧
        p.1 ≠ .HeapLength := by
  have glob : word_gc_fun_assum c s → HOL.FDOM s .Globals := fun a => a.1 _ (Or.inl rfl)
  have t : ∀ n, n < 7 → store_name.Temp (HOL.n2w n) ≠ .Temp (HOL.n2w 29) := by
    intro n hn e
    injection e with e
    have d : HOL.dimindex (Fin 5) = 5 := by
      exact _root_.Aux.dimindex_fin 5 (by omega)
    have := congrArg BitVec.toNat e
    simp only [HOL.n2w, BitVec.toNat_ofNat] at this
    rw [d] at this
    omega
  unfold word_gc_fun at h
  cases hk : c.gc_kind with
  | None =>
    simp only [hk] at h
    split at h
    next ha =>
      cases h
      refine ⟨_, rfl, ?_, ?_⟩
      · unfold HOL.FDOM; rw [lookup_updates _ _ _ (by simp)]; exact glob ha
      · simp
    next => cases h
  | Simple =>
    simp only [hk] at h
    split at h
    next ha =>
      cases h
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [HOL.FDOM, HOL.FUPDATE_LIST, HOL.FUPDATE]
      · simp
    next => cases h
  | Generational g =>
    simp only [hk] at h
    split at h
    next => cases h
    next ha =>
      split at h
      all_goals
        split at h
        next =>
          cases h
          refine ⟨_, rfl, ?_, ?_⟩
          · simp [HOL.FDOM, HOL.FUPDATE_LIST, HOL.FUPDATE]
          · simp [t]
        next => cases h
hol4_add_simps «data_to_word».«arch_size»
hol4_del_simps «NORMEQ_CONV»
hol4_del_simps «lift_disj_eq» «lift_imp_disj»
hol4_add_simps «integer_word».«i2w_pos» «integer_word».«i2w_w2i» «integer_word».«i2w_minus_1» «data_to_word».«get_lowerbits_def» «data_to_word».«make_ptr_def» «data_to_word».«make_cons_ptr_def»
hol4_del_simps «fromAList_def»

end Aux.M20Gc

namespace data_to_word_gcProof
open HOL
open data_to_word (config)
open stackLang (AllocSize BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd Globals Handler HeapLength Temp store_name)
open wordProps (gc_fun_ok)
open wordSem (word_loc)
open word_gcFunctions (word_gc_fun)

/- HOL4: word_gc_fun c (xs,m,dm,s) = SOME (ys,m1,s1) ⇒
  FLOOKUP s1 AllocSize = FLOOKUP s AllocSize ∧ FLOOKUP s1 Handler = FLOOKUP s Handler ∧
  FLOOKUP s1 CodeBuffer = FLOOKUP s CodeBuffer ∧ FLOOKUP s1 CodeBufferEnd = FLOOKUP s CodeBufferEnd ∧
  FLOOKUP s1 BitmapBuffer = FLOOKUP s BitmapBuffer ∧ FLOOKUP s1 BitmapBufferEnd = FLOOKUP s BitmapBufferEnd ∧
  FLOOKUP s1 (Temp 29w) = FLOOKUP s (Temp 29w) ∧ FLOOKUP s1 HeapLength = FLOOKUP s HeapLength ∧ Globals ∈ FDOM s1 -/
theorem word_gc_fun_IMP {α : Type} (c : config) (xs : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) (ys : List (word_loc α)) (m1 : word α → word_loc α) (s1 : fmap store_name (word_loc α)) :
    word_gc_fun c (xs, m, dm, s) = some (ys, m1, s1) →
      FLOOKUP s1 AllocSize = FLOOKUP s AllocSize ∧
        FLOOKUP s1 Handler = FLOOKUP s Handler ∧
          FLOOKUP s1 CodeBuffer = FLOOKUP s CodeBuffer ∧
            FLOOKUP s1 CodeBufferEnd = FLOOKUP s CodeBufferEnd ∧
              FLOOKUP s1 BitmapBuffer = FLOOKUP s BitmapBuffer ∧
                FLOOKUP s1 BitmapBufferEnd = FLOOKUP s BitmapBufferEnd ∧
                  FLOOKUP s1 (Temp (n2w 29)) = FLOOKUP s (Temp (n2w 29)) ∧
                    FLOOKUP s1 HeapLength = FLOOKUP s HeapLength ∧ IN Globals (FDOM s1) := by
  intro h
  obtain ⟨l, e, hg, hl⟩ := Aux.M20Gc.shape c xs m dm s ys m1 s1 h
  have key : ∀ k, (∀ p ∈ l, p.1 ≠ k) → FLOOKUP s1 k = FLOOKUP s k := by
    intro k hk
    rw [e]; exact Aux.M20Gc.lookup_updates k l s hk
  exact ⟨key _ (fun p hp => (hl p hp).1), key _ (fun p hp => (hl p hp).2.1),
    key _ (fun p hp => (hl p hp).2.2.1), key _ (fun p hp => (hl p hp).2.2.2.1),
    key _ (fun p hp => (hl p hp).2.2.2.2.1), key _ (fun p hp => (hl p hp).2.2.2.2.2.1),
    key _ (fun p hp => (hl p hp).2.2.2.2.2.2.1), key _ (fun p hp => (hl p hp).2.2.2.2.2.2.2), hg⟩

/- HOL4: gc_fun_ok (word_gc_fun c1) -/
theorem gc_fun_ok_word_gc_fun {α : Type} (c1 : config) : gc_fun_ok (word_gc_fun c1 : wordSem.gc_fun_type α) := by
  intro wl m d s wl1 m1 s1 hH h
  have app : ∀ x : stackLang.store_name, x ≠ .Handler →
      HOL.FAPPLY (HOL.fdomsub s stackLang.store_name.Handler) x = HOL.FAPPLY s x :=
    fun x hx => Aux.M20Gc.app_sub s _ x hx
  unfold word_gcFunctions.word_gc_fun at h ⊢
  simp only [Aux.M20Gc.assum_sub, Aux.M20Gc.partial_sub,
    app .OtherHeap (by simp), app .CurrHeap (by simp), app .HeapLength (by simp),
    app .Globals (by simp), app .GenStart (by simp), app .EndOfHeap (by simp),
    app .AllocSize (by simp)] at h
  cases hk : c1.gc_kind with
  | None =>
    simp only [hk] at h ⊢
    split at h
    next ha =>
      cases h
      rw [if_pos ha]
      have r := Aux.M20Gc.restore s .Handler
        [(stackLang.store_name.NextFree, wordSem.word_loc.Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap))),
         (.TriggerGC, .Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap))),
         (.EndOfHeap, .Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap)))] hH (by simp)
      exact ⟨rfl, r.1, by rw [← r.2]⟩
    next => cases h
  | Simple =>
    simp only [hk] at h ⊢
    split at h
    next ha =>
      cases h
      rw [if_pos ha]
      refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_full _ _ _ _ _ _), ?_⟩
      refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
      rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
    next => cases h
  | Generational g =>
    simp only [hk] at h ⊢
    split at h
    next => cases h
    next ha =>
      rw [if_neg ha]
      split at h
      next hp =>
        rw [if_pos hp]
        split at h
        next hc =>
          cases h
          rw [if_pos hc]
          refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_pfull _ _ _ _ _ _ _ _ _), ?_⟩
          refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
          rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
        next => cases h
      next hp =>
        rw [if_neg hp]
        split at h
        next hc =>
          cases h
          rw [if_pos hc]
          refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_gen_gc _ _ _ _ _ _ _), ?_⟩
          refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
          rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
        next => cases h

end data_to_word_gcProof

#print axioms data_to_word_gcProof.word_gc_fun_IMP
#print axioms data_to_word_gcProof.gc_fun_ok_word_gc_fun

namespace data_to_word_gcProof
open HOL
open asm (Imm Reg arch_width arch_width_bits binop reg_imm)
open ast (shift)
open backendProps (option_le)
open backend_common (is_exn_tag metadata word_shift)
open bvlSem (ref)
open copying_gc (full_gc)
open dataSem (Boolv bignum_digits cut_state_opt extract_stack global_to_vs initial_state isBool limits no_thunks_in_refs size_of size_of_heap size_of_heap_args size_of_stack stack v)
open data_to_word (Add_code Add_location AllocVar AnyArith_code AnyArith_location Div_code Div_location FromList_code FromList_location Generational GiveUp Mod_code Mod_location Mul_code Mul_location None RefArray_code RefArray_location RefByte_code RefByte_location Replicate_code Replicate_location Simple Sub_code Sub_location adjust_set adjust_sets adjust_var comp conf_ok config gc_kind make_byte_header make_header shift_length small_int small_shift_length)
open data_to_word_memoryProof (abs_ml_inv all_reachable_from_roots all_vs bc_ref_inv blocks_unique data_length data_pointers gen_starts_in_store get_addr get_lowerbits glob_real_inv heap_in_memory_store isMutTag isRef lookup_len make_gc_conf memory_rel reachable_refs tag v_inv word_addr word_el word_heap word_ml_inv word_payload)
open ffi (ffi_state)
open gc_combined (gc_combined gen_state)
open gc_shared (DataElement Pointer el_length gc_edge gc_forward_ptr gc_state heap_address heap_drop heap_element heap_expand heap_length heap_lookup heap_segment heap_split heap_take isDataElement isSomeDataElement reachable_addresses)
open gen_gc (gc_move_refs gen_gc gen_gc_conf)
open gen_gc_partial (gc_move_ref_list gen_gc_partial_conf partial_gc)
open misc (fromList2 good_dimindex word_list word_list_exists)
open mlstring (mlstring)
open semanticPrimitives (Rerr Rraise error_result)
open set_sep (SEP_EXISTS STAR fun2set one)
open sptree (delete domain fromAList fromList insert inter list_insert lookup mk_BN mk_BS subspt toAList toList toListA union wf)
open stackLang (AllocSize CurrHeap Globals HeapLength NextFree Temp TriggerGC store_name)
open wordLang (Const Load Lookup Op Shift Var exp)
open wordProps (s_key_eq)
open wordSem (Error Exception Loc MustTerminate_limit NotEnoughSpace Result StackFrame Word alloc bad_dest_args buffer cut_envs cut_names dec_stack enc_stack flush_state gc get_store get_var_imm has_space isWord is_fwd_ptr mem_load set_store set_vars stack_frame stack_size the_words word_exp word_loc word_op word_sh)
open word_gcFunctions (glob_real is_ref_header memcpy new_trig ptr_to_addr word_full_gc word_gc_fun word_gc_move word_gc_move_list word_gc_move_loop word_gc_move_roots word_gen_gc word_gen_gc_can_do_partial word_gen_gc_move word_gen_gc_move_data word_gen_gc_move_list word_gen_gc_move_loop word_gen_gc_move_refs word_gen_gc_move_roots word_gen_gc_partial word_gen_gc_partial_full word_gen_gc_partial_move word_gen_gc_partial_move_data word_gen_gc_partial_move_list word_gen_gc_partial_move_ref_list word_gen_gc_partial_move_roots)
open word_simpProof (gc_fun_const_ok)

/- HOL4: adjust_set names = adjust_set names -/
theorem compiler_adjust_set (names : spt Unit) : data_to_word.adjust_set names = adjust_set names := by
  hol4 ⟨⟩ (simp_ [data_to_word.adjust_set_def, adjust_set_def])
attribute [hol_ss] compiler_adjust_set

/- HOL4: ∀n xs. n ≤ LENGTH xs ⇒ ∃ys zs. xs = ys ++ zs ∧ LENGTH zs = n -/
theorem LESS_EQ_IMP_APPEND_ALT {α : Type} [Nonempty α] (n : Nat) (xs : List α) :
    n ≤ LENGTH xs → ∃ ys zs, xs = APPEND ys zs ∧ LENGTH zs = n := by
  replayed

/- HOL4: ∀w n. dimindex (:α) ≤ n ⇒ w ≫ n = w ≫ (dimindex (:α) − 1) -/
theorem word_asr_dimindex {α : Type} [Nonempty α] (w : word α) (n : Nat) :
    dimindex α ≤ n → word_asr w n = word_asr w (dimindex α - 1) := by
  replayed

/- HOL4: ∀a b. (a * b) ' 0 ⇔ a ' 0 ∧ b ' 0 -/
theorem WORD_MUL_BIT0 {α : Type} [Nonempty α] (a : word α) (b : word α) :
    fcp_index (word_mul a b) 0 = (fcp_index a 0 ∧ fcp_index b 0) := by
  replayed

/- HOL4: i < dimindex (:α) ⇒ ((w ≪ n) ' i ⇔ n ≤ i ∧ w ' (i − n)) -/
theorem word_lsl_index {α : Type} [Nonempty α] (i : Nat) (w : word α) (n : Nat) :
    i < dimindex α → fcp_index (word_lsl w n) i = (n ≤ i ∧ fcp_index w (i - n)) := by
  hol4 ⟨⟩ (rw_ [word_lsl_def, fcp.FCP_BETA])

/- HOL4: i < dimindex (:α) ⇒ ((w ⋙ n) ' i ⇔ i + n < dimindex (:α) ∧ w ' (i + n)) -/
theorem word_lsr_index {α : Type} [Nonempty α] (i : Nat) (w : word α) (n : Nat) :
    i < dimindex α → fcp_index (word_lsr w n) i = (i + n < dimindex α ∧ fcp_index w (i + n)) := by
  hol4 ⟨⟩ (rw_ [word_lsr_def, fcp.FCP_BETA])

/- HOL4: ∀w n. aligned n w ⇒ w ⋙ n ≪ n = w -/
theorem lsr_lsl {α : Type} [Nonempty α] (w : word α) (n : Nat) : aligned n w → word_lsl (word_lsr w n) n = w := by
  hol4 ⟨w n⟩ (simp_ [aligned_def, alignment.align_shift])

/- HOL4: n < dimindex (:α) ⇒ (w ' n ⇔ w && n2w (2 ** n) ≠ 0w) -/
theorem word_index_test {α : Type} [Nonempty α] (n : Nat) (w : word α) :
    n < dimindex α → fcp_index w n = ¬word_and w (n2w (2 ^ n)) = n2w 0 := by
  replayed

/- HOL4: ∀w. w && 1w = 0w ⇔ ¬w ' 0 -/
theorem word_and_one_eq_0_iff {α : Type} [Nonempty α] (w : word α) :
    (word_and w (n2w 1) = n2w 0) = ¬fcp_index w 0 := by
  replayed

/- HOL4: ∀w. w ' 0 ⇔ 1w && w ≠ 0w -/
theorem word_index_0 {α : Type} [Nonempty α] (w : word α) : fcp_index w 0 = ¬word_and (n2w 1) w = n2w 0 := by
  hol4 ⟨w⟩ (metis_tac [word_and_one_eq_0_iff, WORD_AND_COMM])

/- HOL4: ABS (&w2n w) = &w2n w -/
theorem ABS_w2n {α : Type} [Nonempty α] (w : word α) : ABS (int_of_num (w2n w)) = int_of_num (w2n w) := by
  hol4 ⟨⟩ (rw_ [integer.INT_ABS_EQ_ID])
attribute [hol_ss] ABS_w2n

/- HOL4: ∀w. n2mw (w2n w) = if w = 0w then [] else [w] -/
theorem n2mw_w2n {α : Type} [Nonempty α] (w : word α) : n2mw (w2n w) = if w = n2w 0 then [] else [w] := by
  replayed

/- HOL4: get_var n (set_var n w s) = SOME w -/
theorem get_var_set_var {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (w : word_loc α) (s : wordSem.state α β γ) :
    wordSem.get_var n (wordSem.set_var n w s) = some w := by
  replayed
attribute [hol_ss] get_var_set_var

/- HOL4: set_var n v (set_var n w s) = set_var n v s -/
theorem set_var_set_var {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (v : word_loc α) (w : word_loc α) (s : wordSem.state α β γ) :
    wordSem.set_var n v (wordSem.set_var n w s) = wordSem.set_var n v s := by
  hol4 ⟨⟩ (fs [wordSem.state_component_equality, wordSem.set_var_def, insert_shadow])
attribute [hol_ss] set_var_set_var

/- HOL4: toAList LN = [] -/
theorem toAList_LN {α : Type} [Nonempty α] : (toAList LN : List (Nat × α)) = [] := by
  hol4 ⟨⟩ (EVAL_TAC)
attribute [hol_ss] toAList_LN

/- HOL4: isEmpty (adjust_set LN) -/
theorem adjust_set_LN {α : Type} [Nonempty α] : adjust_set (LN : spt α) = LN := by
  hol4 ⟨⟩ (rw_ [adjust_set_def, fromAList_def])
attribute [hol_ss] adjust_set_LN

/- HOL4: (push_env y opt t).termdep = t.termdep -/
theorem push_env_termdep {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (y : spt (word_loc α) × spt (word_loc α)) (opt : Option (Nat × wordLang.prog × Nat × Nat)) (t : wordSem.state α β γ) :
    wordSem.state.termdep (wordSem.push_env y opt t) = wordSem.state.termdep t := by
  hol4 ⟨⟩ (Cases_on opt
  \\ TRY (PairCases_on x)
  \\ fs [wordSem.push_env_def]
  \\ pairarg_tac
  \\ fs [])

/- HOL4: ¬MEM n (MAP FST xs) ∧ d = e ⇒ ALOOKUP (xs ++ [(n,d)] ++ ys) n = SOME e -/
theorem ALOOKUP_SKIP_LEMMA {α β : Type} [Nonempty α] [Nonempty β] (n : α) (xs : List (α × β)) (d : β) (e : β) (ys : List (α × β)) :
    ¬MEM n (MAP Prod.fst xs) ∧ d = e → ALOOKUP (APPEND (APPEND xs [(n, d)]) ys) n = some e := by
  hol4 ⟨⟩ (fs [ALOOKUP_APPEND]
  \\ fs [GSYM ALOOKUP_NONE])

/- HOL4: LAST (x::xs) = (if xs = [] then x else LAST xs) ∧ FRONT (x::xs) = if xs = [] then [] else x::FRONT xs -/
theorem LAST_EQ {α : Type} [Nonempty α] (x : α) (xs : List α) :
    (LAST (x :: xs) = if xs = [] then x else LAST xs) ∧ FRONT (x :: xs) = if xs = [] then [] else x :: FRONT xs := by
  hol4 ⟨⟩ (Cases_on xs
  \\ fs [])

/- HOL4: ∀xs1 ys1 xs n y ys x P.
    LASTN n xs1 = x::xs ∧ LIST_REL P xs1 ys1 ⇒ ∃y ys. LASTN n ys1 = y::ys ∧ P x y ∧ LIST_REL P xs ys -/
theorem LASTN_LIST_REL_LEMMA {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (xs1 : List α) (ys1 : List β) (xs : List α) (n : Nat) (y : γ) (ys : δ) (x : α) (P : α → β → Prop) :
    LASTN n xs1 = x :: xs ∧ LIST_REL P xs1 ys1 → ∃ y ys, LASTN n ys1 = y :: ys ∧ P x y ∧ LIST_REL P xs ys := by
  replayed

/- HOL4: ∀xs n y ys. n ≤ LENGTH xs ⇒ LASTN n xs = y::ys ⇒ LENGTH (y::ys) = n -/
theorem LASTN_CONS_IMP_LENGTH {α : Type} [Nonempty α] (xs : List α) (n : Nat) (y : α) (ys : List α) :
    n ≤ LENGTH xs → LASTN n xs = y :: ys → LENGTH (y :: ys) = n := by
  replayed

/- HOL4: ∀xs n ys. n ≤ LENGTH xs ∧ LASTN n xs = ys ⇒ ∃zs. xs = zs ++ ys ∧ LENGTH ys = n -/
theorem LASTN_IMP_APPEND {α : Type} [Nonempty α] (xs : List α) (n : Nat) (ys : List α) :
    n ≤ LENGTH xs ∧ LASTN n xs = ys → ∃ zs, xs = APPEND zs ys ∧ LENGTH ys = n := by
  replayed

/- HOL4: ∀xs x. xs ≠ [] ⇒ LAST (x::xs) = LAST xs -/
theorem NOT_NIL_IMP_LAST {α : Type} [Nonempty α] (xs : List α) (x : α) : ¬xs = [] → LAST (x :: xs) = LAST xs := by
  hol4 ⟨xs x⟩ (Cases
  \\ fs [])

/- HOL4: IS_SOME (if b then x else y) ⇔ if b then IS_SOME x else IS_SOME y -/
theorem IS_SOME_IF {α : Type} [Nonempty α] (b : Prop) (x : Option α) (y : Option α) :
    IS_SOME (if b then x else y) = if b then IS_SOME x else IS_SOME y := by
  hol4 ⟨⟩ (Cases_on b
  \\ fs [])

/- HOL4: ∀l x. IS_SOME (ALOOKUP l x) ⇔ MEM x (MAP FST l) -/
theorem IS_SOME_ALOOKUP_EQ {α β : Type} [Nonempty α] [Nonempty β] (l : List (α × β)) (x : α) :
    IS_SOME (ALOOKUP l x) = MEM x (MAP Prod.fst l) := by
  hol4 ⟨l x⟩ (Induct
  \\ fs []
  \\ Cases
  \\ fs [ALOOKUP_def]
  \\ rw_ [])

/- HOL4: ∀l x y. MEM (x,y) l ⇒ IS_SOME (ALOOKUP l x) -/
theorem MEM_IMP_IS_SOME_ALOOKUP {α β : Type} [Nonempty α] [Nonempty β] (l : List (α × β)) (x : α) (y : β) :
    MEM (x, y) l → IS_SOME (ALOOKUP l x) := by
  hol4 ⟨l x y⟩ (fs [IS_SOME_ALOOKUP_EQ, MEM_MAP, EXISTS_PROD]
  \\ metis_tac [])

/- HOL4: x ∉ s ⇒ (s ⊆ x INSERT t ⇔ s ⊆ t) -/
theorem SUBSET_INSERT_EQ_SUBSET {α : Type} [Nonempty α] (x : α) (s : α → Prop) (t : α → Prop) :
    ¬IN x s → SUBSET s (INSERT x t) = SUBSET s t := by
  replayed

/- HOL4: ∀xs ys P n. LIST_REL P xs ys ∧ n < LENGTH ys ⇒ P xs❲n❳ ys❲n❳ -/
theorem EVERY2_IMP_EL {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (ys : List β) (P : α → β → Prop) (n : Nat) :
    LIST_REL P xs ys ∧ n < LENGTH ys → P (EL n xs) (EL n ys) := by
  hol4 ⟨xs ys P n⟩ (Induct
  \\ Cases_on ys
  \\ fs []
  \\ rw_ []
  \\ Cases_on n
  \\ fs [])

/- HOL4: ∀x v. (FST x,v) = x ⇔ v = SND x -/
theorem FST_PAIR_EQ {α β : Type} [Nonempty α] [Nonempty β] (x : α × β) (v : β) :
    ((Prod.fst x, v) = x) = (v = Prod.snd x) := by
  hol4 ⟨x v⟩ (Cases
  \\ fs [])

/- HOL4: ∀xs1 xs2 zs P. LIST_REL P (xs1 ++ xs2) zs ⇒ ∃zs1 zs2. zs = zs1 ++ zs2 ∧ LIST_REL P xs1 zs1 ∧ LIST_REL P xs2 zs2 -/
theorem EVERY2_APPEND_IMP {α β : Type} [Nonempty α] [Nonempty β] (xs1 : List α) (xs2 : List α) (zs : List β) (P : α → β → Prop) :
    LIST_REL P (APPEND xs1 xs2) zs → ∃ zs1 zs2, zs = APPEND zs1 zs2 ∧ LIST_REL P xs1 zs1 ∧ LIST_REL P xs2 zs2 := by
  replayed

/- HOL4: ∀xs. ZIP (MAP FST xs,MAP SND xs) = xs -/
theorem ZIP_ID {α β : Type} [Nonempty α] [Nonempty β] (xs : List (α × β)) :
    ZIP (MAP Prod.fst xs, MAP Prod.snd xs) = xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [])

/- HOL4: ∀xs k l d q r. FOLDL (λ(i,t) a. (i + d,insert i a t)) (k,l) xs = (q,r) ⇒ q = LENGTH xs * d + k -/
theorem FOLDL_LENGTH_LEMMA {α : Type} [Nonempty α] (xs : List α) (k : Nat) (l : spt α) (d : Nat) (q : Nat) (r : spt α) :
    FOLDL (fun (i, t) => fun a => (i + d, sptree.insert i a t)) (k, l) xs = (q, r) → q = LENGTH xs * d + k := by
  hol4 ⟨xs k l d q r⟩ (Induct
  \\ fs [FOLDL]
  \\ rw_ []
  \\ res_tac
  \\ fs [MULT_CLAUSES])

/- HOL4: ∀xs y. fromList (SNOC y xs) = insert (LENGTH xs) y (fromList xs) -/
theorem fromList_SNOC {α : Type} [Nonempty α] (xs : List α) (y : α) :
    fromList (SNOC y xs) = sptree.insert (LENGTH xs) y (fromList xs) := by
  replayed

/- HOL4: ∀xs y. fromList2 (SNOC y xs) = insert (2 * LENGTH xs) y (fromList2 xs) -/
theorem fromList2_SNOC {α : Type} [Nonempty α] (xs : List α) (y : α) :
    fromList2 (SNOC y xs) = sptree.insert (2 * LENGTH xs) y (fromList2 xs) := by
  replayed

/- HOL4: ∀xs ys xs1 ys1. LENGTH xs = LENGTH ys ⇒ flat (xs ++ xs1) (ys ++ ys1) = flat xs ys ++ flat xs1 ys1 -/
theorem flat_APPEND {α : Type} [Nonempty α] (xs : List stack) (ys : List (stack_frame α)) (xs1 : List stack) (ys1 : List (stack_frame α)) :
    LENGTH xs = LENGTH ys → flat (APPEND xs xs1) (APPEND ys ys1) = APPEND (flat xs ys) (flat xs1 ys1) := by
  hol4 ⟨xs ys xs1 ys1⟩ (Induct
  \\ Cases_on ys
  \\ fs [flat_def]
  \\ rw_ []
  \\ Cases_on h'
  \\ Cases_on h
  \\ TRY (Cases_on o')
  \\ fs [flat_def])

/- HOL4: (adjust_var n − 2) DIV 2 = n -/
theorem adjust_var_DIV_2 (n : Nat) : (adjust_var n - 2) / 2 = n := by
  hol4 ⟨⟩ (fs [adjust_var_def, MULT_DIV])

/- HOL4: adjust_var n DIV 2 = n + 1 -/
theorem adjust_var_DIV_2_ANY (n : Nat) : adjust_var n / 2 = n + 1 := by
  hol4 ⟨⟩ (fs [adjust_var_def, ADD_DIV_ADD_DIV])

/- HOL4: EVEN (adjust_var n) -/
theorem EVEN_adjust_var (n : Nat) : EVEN (adjust_var n) := by
  hol4 ⟨⟩ (fs [adjust_var_def, EVEN_MOD2, MOD_TIMES])

/- HOL4: adjust_var n = <..num comp'n..> ⇔ EVEN <..num comp'n..> ∧ <..num comp'n..> ≠ 0 ∧ n = (<..num comp'n..> − 2) DIV 2 -/
theorem adjust_var_eq_numeral (n : Nat) (k : Nat) :
    (adjust_var n = NUMERAL k) = (EVEN (NUMERAL k) ∧ ¬NUMERAL k = 0 ∧ n = (NUMERAL k - 2) / 2) := by
  hol4 ⟨⟩ (qabbrev_tac kk = (NUMERAL k)
  \\ pop_assum kall_tac
  \\ fs [adjust_var_def]
  \\ fs [EVEN_EXISTS]
  \\ rw_ []
  \\ eq_tac
  \\ rw_ []
  >- (qexists_tac (n+1)
   \\ fs [])
  \\ fs [MULT_DIV]
  \\ Cases_on m
  \\ fs [LEFT_ADD_DISTRIB]
  \\ fs [MULT_DIV])
attribute [hol_ss] adjust_var_eq_numeral

/- HOL4: adjust_var n ≠ 0 -/
theorem adjust_var_NEQ_0 (n : Nat) : ¬adjust_var n = 0 := by
  hol4 ⟨⟩ (fs [adjust_var_def])
attribute [hol_ss] adjust_var_NEQ_0

/- HOL4: adjust_var n ≠ 1 -/
theorem adjust_var_NEQ_1 (n : Nat) : ¬adjust_var n = 1 := by
  replayed

/- HOL4: adjust_var n ≠ 0 ∧ adjust_var n ≠ 1 ∧ adjust_var n ≠ 3 ∧ adjust_var n ≠ 5 ∧ adjust_var n ≠ 7 ∧ adjust_var n ≠ 9 ∧
  adjust_var n ≠ 11 ∧ adjust_var n ≠ 13 -/
theorem adjust_var_NEQ (n : Nat) :
    ¬adjust_var n = 0 ∧
      ¬adjust_var n = 1 ∧
        ¬adjust_var n = 3 ∧
          ¬adjust_var n = 5 ∧ ¬adjust_var n = 7 ∧ ¬adjust_var n = 9 ∧ ¬adjust_var n = 11 ∧ ¬adjust_var n = 13 := by
  replayed
attribute [hol_ss] adjust_var_NEQ

/- HOL4: x = y ⇔ (IS_SOME x ⇔ IS_SOME y) -/
theorem unit_opt_eq (x : Option Unit) (y : Option Unit) : (x = y) = (IS_SOME x = IS_SOME y) := by
  hol4 ⟨⟩ (Cases_on x
  \\ Cases_on y
  \\ fs [])

/- HOL4: adjust_var n = adjust_var m ⇔ n = m -/
theorem adjust_var_11 (n : Nat) (m : Nat) : (adjust_var n = adjust_var m) = (n = m) := by
  hol4 ⟨⟩ (fs [adjust_var_def, EQ_MULT_LCANCEL])

/- HOL4: lookup (adjust_var n) (adjust_set s) = lookup n s -/
theorem lookup_adjust_var_adjust_set (n : Nat) (s : spt Unit) :
    lookup (adjust_var n) (adjust_set s) = lookup n s := by
  replayed

/- HOL4: adjust_var n ∈ domain (adjust_set s) ⇔ n ∈ domain s -/
theorem adjust_var_IN_adjust_set (n : Nat) (s : spt Unit) :
    IN (adjust_var n) (domain (adjust_set s)) = IN n (domain s) := by
  hol4 ⟨⟩ (fs [domain_lookup, lookup_adjust_var_adjust_set])

/- HOL4: (x = NONE ⇔ y = NONE) ⇔ (IS_SOME x ⇔ IS_SOME y) -/
theorem none_opt_eq {α β : Type} [Nonempty α] [Nonempty β] (x : Option α) (y : Option β) :
    ((x = none) = (y = none)) = (IS_SOME x = IS_SOME y) := by
  hol4 ⟨⟩ (Cases_on x
  \\ Cases_on y
  \\ fs [])

/- HOL4: lookup (adjust_var n) (adjust_set s) = NONE ⇔ lookup n s = NONE -/
theorem lookup_adjust_var_adjust_set_NONE {α : Type} [Nonempty α] (n : Nat) (s : spt α) :
    (lookup (adjust_var n) (adjust_set s) = none) = (lookup n s = none) := by
  replayed

/- HOL4: lookup (adjust_var n) (adjust_set s) = SOME () ⇔ IS_SOME (lookup n s) -/
theorem lookup_adjust_var_adjust_set_SOME_UNIT {α : Type} [Nonempty α] (n : Nat) (s : spt α) :
    (lookup (adjust_var n) (adjust_set s) = some ()) = IS_SOME (lookup n s) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (ys ++ join_env l1 (toAList (inter l2 (adjust_set l1))) ++ xs) ∧
  lookup n l1 = SOME x ∧ lookup (adjust_var n) l2 = SOME w ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    (ys ++ [(x,w)] ++ join_env l1 (toAList (inter l2 (adjust_set l1))) ++ xs) -/
theorem word_ml_inv_lookup {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (ys : List (v × word_loc α)) (l1 : spt v) (l2 : spt (word_loc α)) (xs : List (v × word_loc α)) (n : Nat) (x : v) (w : word_loc α) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND (APPEND ys (join_env l1 (toAList (inter l2 (adjust_set l1))))) xs) ∧
        lookup n l1 = some x ∧ lookup (adjust_var n) l2 = some w →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND (APPEND (APPEND ys [(x, w)]) (join_env l1 (toAList (inter l2 (adjust_set l1))))) xs) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) ∧
  get_var n ll = SOME x ∧ get_var (adjust_var n) t = SOME w ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    ([(x,w)] ++ join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) -/
theorem word_ml_inv_get_var_IMP_lemma {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (ll : spt v) (t : wordSem.state α β γ) (envs : List (v × word_loc α)) (n : Nat) (x : v) (w : word_loc α) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll)))) envs) ∧
        dataSem.get_var n ll = some x ∧ wordSem.get_var (adjust_var n) t = some w →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND (APPEND [(x, w)] (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll))))) envs) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) ∧
  get_var n s.locals = SOME x ∧ get_var (adjust_var n) t = SOME w ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ([(x,w)] ++ join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) -/
theorem word_ml_inv_get_var_IMP {ε δ γ β α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (s : dataSem.state β γ) (t : wordSem.state α δ ε) (envs : List (v × word_loc α)) (n : Nat) (x : v) (w : word_loc α) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) ∧
        dataSem.get_var n (dataSem.state.locals s) = some x ∧ wordSem.get_var (adjust_var n) t = some w →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND
          (APPEND [(x, w)]
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s))))))
          envs) := by
  exact word_ml_inv_lookup heap be a sp sp1 gens limit ts c refs []
    (dataSem.state.locals s) (wordSem.state.locals t) envs n x w

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) ∧
  get_vars n ll = SOME x ∧ get_vars (MAP adjust_var n) t = SOME w ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    (ZIP (x,w) ++ join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) -/
theorem word_ml_inv_get_vars_IMP_lemma {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (ll : spt v) (t : wordSem.state α β γ) (envs : List (v × word_loc α)) (n : List Nat) (x : List v) (w : List (word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll)))) envs) ∧
        dataSem.get_vars n ll = some x ∧ wordSem.get_vars (MAP adjust_var n) t = some w →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND (APPEND (ZIP (x, w)) (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll))))) envs) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) ∧ get_vars n s.locals = SOME x ∧
  get_vars (MAP adjust_var n) t = SOME w ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    (ZIP (x,w) ++ join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) -/
theorem word_ml_inv_get_vars_IMP {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (s : dataSem.state β γ) (t : wordSem.state α δ ε) (envs : List (v × word_loc α)) (n : List Nat) (x : List v) (w : List (word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) ∧
        dataSem.get_vars n (dataSem.state.locals s) = some x ∧ wordSem.get_vars (MAP adjust_var n) t = some w →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND
          (APPEND (ZIP (x, w))
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s))))))
          envs) := by
  replayed

/- HOL4: n ≠ 0 ∧ EVEN n ⇒ adjust_var ((n − 2) DIV 2) = n -/
theorem IMP_adjust_var (n : Nat) : ¬n = 0 ∧ EVEN n → adjust_var ((n - 2) / 2) = n := by
  hol4 ⟨⟩ (fs [EVEN_EXISTS]
  \\ rw_ []
  \\ Cases_on m
  \\ fs [MULT_CLAUSES]
  \\ once_rewrite_tac [MULT_COMM]
  \\ fs [MULT_DIV]
  \\ fs [adjust_var_def]
  \\ decide_tac)

/- HOL4: ∀x. x = SOME () ⇔ IS_SOME x -/
theorem unit_some_eq_IS_SOME (x : Option Unit) : (x = some ()) = IS_SOME x := by
  hol4 ⟨x⟩ (Cases
  \\ fs [])

/- HOL4: IS_SOME (lookup k m) ⇔ k ∈ domain m -/
theorem IS_SOME_lookup_domain {α : Type} [Nonempty α] (k : Nat) (m : spt α) :
    IS_SOME (lookup k m) = IN k (domain m) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ([(x,w)] ++ join_env d (toAList (inter l (adjust_set d))) ++ xs) ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
    (join_env (insert dest x d) (toAList (inter (insert (adjust_var dest) w l) (adjust_set (insert dest x d)))) ++ xs) -/
theorem word_ml_inv_insert {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (x : v) (w : word_loc α) (d : spt v) (l : spt (word_loc α)) (xs : List (v × word_loc α)) (dest : Nat) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND (APPEND [(x, w)] (join_env d (toAList (inter l (adjust_set d))))) xs) →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        (APPEND
          (join_env (sptree.insert dest x d)
            (toAList (inter (sptree.insert (adjust_var dest) w l) (adjust_set (sptree.insert dest x d)))))
          xs) := by
  replayed

/- HOL4: 1w && (w ‖ 1w) = 1w -/
theorem one_and_or_1 {α : Type} [Nonempty α] (w : word α) : word_and (n2w 1) (word_or w (n2w 1)) = n2w 1 := by
  hol4 ⟨⟩ (word_bit_eq [word_index])

/- HOL4: 3w && (w ‖ 3w) = 3w -/
theorem one_and_or_3 {α : Type} [Nonempty α] (w : word α) : word_and (n2w 3) (word_or w (n2w 3)) = n2w 3 := by
  hol4 ⟨⟩ (word_bit_eq [word_index])

/- HOL4: ODD n ⇒ n2w n ≠ 0w -/
theorem ODD_not_zero {α : Type} [Nonempty α] (n : Nat) : ODD n → ¬(n2w n : word α) = n2w 0 := by
  replayed

/- HOL4: 3w ≠ 0w -/
theorem three_not_0 {α : Type} [Nonempty α] : ¬(n2w 3 : word α) = n2w 0 := by
  hol4 ⟨⟩ (match_mp_tac ODD_not_zero
  \\ fs [])
attribute [hol_ss] three_not_0

/- HOL4: 3w && w ≪ 2 = 0w -/
theorem three_and_shift_2 {α : Type} [Nonempty α] (w : word α) : word_and (n2w 3) (word_lsl w 2) = n2w 0 := by
  replayed

/- HOL4: 3w ⋙ 2 = 0w -/
theorem shift_to_zero {α : Type} [Nonempty α] : (word_lsr (n2w 3) 2 : word α) = n2w 0 := by
  replayed

/- HOL4: ∀w n k. n ≤ k ⇒ w ≪ n ⋙ n ≪ k = w ≪ k -/
theorem shift_around_under_big_shift {α : Type} [Nonempty α] (w : word α) (n : Nat) (k : Nat) :
    n ≤ k → word_lsl (word_lsr (word_lsl w n) n) k = word_lsl w k := by
  replayed

/- HOL4: n ≠ 0 ∧ n ≤ m ⇒ (n − 1 -- 0) (w ‖ v ≪ m) = (n − 1 -- 0) w -/
theorem select_shift_out {α : Type} [Nonempty α] (n : Nat) (m : Nat) (w : word α) (v : word α) :
    ¬n = 0 ∧ n ≤ m → word_bits (n - 1) 0 (word_or w (word_lsl v m)) = word_bits (n - 1) 0 w := by
  hol4 ⟨⟩ (word_bit_eq [word_index])

/- HOL4: shift_length conf ≠ 0 -/
theorem shift_length_NOT_ZERO (conf : config) : ¬shift_length conf = 0 := by
  hol4 ⟨⟩ (fs [shift_length_def]
  \\ decide_tac)
attribute [hol_ss] shift_length_NOT_ZERO

/- HOL4: 1w && get_addr conf k a ≠ 0w -/
theorem get_addr_and_1_not_0 {α : Type} [Nonempty α] (conf : config) (k : Nat) (a : word_loc α) :
    ¬word_and (n2w 1) (get_addr conf k a) = n2w 0 := by
  replayed

/- HOL4: 1w ⋙ shift_length conf = 0w -/
theorem one_lsr_shift_length {α : Type} [Nonempty α] (conf : config) :
    (word_lsr (n2w 1) (shift_length conf) : word α) = n2w 0 := by
  replayed

/- HOL4: k * 2 ** shift_length conf < dimword (:α) ⇒ ptr_to_addr conf curr (get_addr conf k a) = curr + n2w k * bytes_in_word -/
theorem ptr_to_addr_get_addr {α : Type} [Nonempty α] (k : Nat) (conf : config) (curr : word α) (a : word_loc α) :
    k * 2 ^ shift_length conf < dimword α →
      ptr_to_addr conf curr (get_addr conf k a) = word_add curr (word_mul (n2w k) bytes_in_word) := by
  replayed

/- HOL4: is_fwd_ptr (Word (w ≪ 2)) ∧ ¬is_fwd_ptr (Word (w ‖ 3w)) -/
theorem is_fws_ptr_OR_3 {α : Type} [Nonempty α] (w : word α) :
    is_fwd_ptr (Word (word_lsl w 2)) ∧ ¬is_fwd_ptr (Word (word_or w (n2w 3))) := by
  replayed

/- HOL4: ¬is_fwd_ptr (Word (w ‖ 15w)) -/
theorem is_fws_ptr_OR_15 {α : Type} [Nonempty α] (w : word α) : ¬is_fwd_ptr (Word (word_or w (n2w 15))) := by
  replayed

/- HOL4: ¬is_fwd_ptr (Word (w ‖ 23w)) -/
theorem is_fws_ptr_OR_10111 {α : Type} [Nonempty α] (w : word α) : ¬is_fwd_ptr (Word (word_or w (n2w 23))) := by
  replayed

/- HOL4: ¬is_fwd_ptr (Word (w ‖ 7w)) -/
theorem is_fws_ptr_OR_7 {α : Type} [Nonempty α] (w : word α) : ¬is_fwd_ptr (Word (word_or w (n2w 7))) := by
  replayed

/- HOL4: (shift_length conf − 1 -- 0) (get_lowerbits conf a) = get_lowerbits conf a ∧
  (small_shift_length conf − 1 -- 0) (get_lowerbits conf a) = get_lowerbits conf a -/
theorem select_get_lowerbits {α : Type} [Nonempty α] (conf : config) (a : word_loc α) :
    word_bits (shift_length conf - 1) 0 (get_lowerbits conf a) = get_lowerbits conf a ∧
      word_bits (small_shift_length conf - 1) 0 (get_lowerbits conf a) = get_lowerbits conf a := by
  replayed

/- HOL4: n ≤ l DIV 2 ** m ∧ k < n ⇒ k * 2 ** m < l -/
theorem LE_DIV_LT_IMP (n : Nat) (l : Nat) (m : Nat) (k : Nat) : n ≤ l / 2 ^ m ∧ k < n → k * 2 ^ m < l := by
  replayed

/- HOL4: (k -- n) w = (k '' n) w ⋙ n -/
theorem word_bits_eq_slice_shift {α : Type} [Nonempty α] (k : Nat) (n : Nat) (w : word α) :
    word_bits k n w = word_lsr (word_slice k n w) n := by
  replayed

/- HOL4: (k '' n) (w ‖ v) = (k '' n) w ‖ (k '' n) v -/
theorem word_slice_or {α : Type} [Nonempty α] (k : Nat) (n : Nat) (w : word α) (v : word α) :
    word_slice k n (word_or w v) = word_or (word_slice k n w) (word_slice k n v) := by
  hol4 ⟨⟩ (word_bit_eq [word_index]
  \\ eq_tac
  \\ rw_ []
  \\ fs [])

/- HOL4: (k '' n) (w ≪ (k + 1)) = 0w -/
theorem word_slice_lsl_eq_0 {α : Type} [Nonempty α] (k : Nat) (n : Nat) (w : word α) :
    word_slice k n (word_lsl w (k + 1)) = n2w 0 := by
  hol4 ⟨⟩ (word_bit_eq [word_index])

/- HOL4: (n '' 2) 3w = 0w -/
theorem word_slice_2_3_eq_0 {α : Type} [Nonempty α] (n : Nat) : (word_slice n 2 (n2w 3) : word α) = n2w 0 := by
  replayed

/- HOL4: can_select (n + 2) 2 (n2w k) ⇒ (n + 1 -- 2) (h ≪ (2 + n) ‖ n2w k ≪ 2 ‖ 3w) = n2w k -/
theorem read_length_lemma {α : Type} [Nonempty α] (n : Nat) (k : Nat) (h : word α) :
    can_select (n + (2 : Nat)) 2 (n2w k : word α) →
      word_bits (n + (1 : Nat)) 2 (word_or (word_lsl h ((2 : Nat) + n)) (word_or (word_lsl (n2w k) 2) (n2w 3))) = n2w k := by
  replayed

/- HOL4: ∀xs a c b m m1 dm b1 ys frame.
    memcpy (n2w (LENGTH xs)) a b m dm = (b1,m1,c) ∧ LENGTH ys = LENGTH xs ∧ LENGTH xs < dimword (:α) ∧
    (frame * word_list a xs * word_list b ys) (fun2set (m,dm)) ⇒
    (frame * word_list a xs * word_list b xs) (fun2set (m1,dm)) ∧ b1 = b + n2w (LENGTH xs) * bytes_in_word ∧ c -/
theorem memcpy_thm {α β : Type} [Nonempty α] [Nonempty β] (xs : List β) (a : word α) (c : Prop) (b : word α) (m : word α → β) (m1 : word α → β) (dm : word α → Prop) (b1 : word α) (ys : List β) (frame : (word α × β → Prop) → Prop) :
    memcpy (n2w (LENGTH xs) : word α) a b m dm = (b1, m1, c) ∧
        LENGTH ys = LENGTH xs ∧
          LENGTH xs < dimword α ∧ STAR (STAR frame (word_list a xs)) (word_list b ys) (fun2set (m, dm)) →
      STAR (STAR frame (word_list a xs)) (word_list b xs) (fun2set (m1, dm)) ∧
        b1 = word_add b (word_mul (n2w (LENGTH xs)) bytes_in_word) ∧ c := by
  replayed

/- HOL4: ∀n xs. n ≤ LENGTH xs ⇒ ∃ys zs. xs = ys ++ zs ∧ LENGTH ys = n -/
theorem LESS_EQ_IMP_APPEND {α : Type} [Nonempty α] (n : Nat) (xs : List α) :
    n ≤ LENGTH xs → ∃ ys zs, xs = APPEND ys zs ∧ LENGTH ys = n := by
  hol4 ⟨n xs⟩ (Induct_on xs
  \\ fs []
  \\ Cases_on n
  \\ fs [LENGTH_NIL]
  \\ rw_ []
  \\ res_tac
  \\ fs []
  \\ rw_ []
  \\ qexists_tac (h::ys)
  \\ fs [])

/- HOL4: ODD n ⇒ ¬is_fwd_ptr (Word (n2w n)) -/
theorem odd_header_not_fwd_ptr {α : Type} [Nonempty α] (n : Nat) :
    ODD n → ¬is_fwd_ptr (Word (n2w n) : word_loc α) := by
  replayed

/- HOL4: word_payload addrs ll tag tt1 conf = (h,ts,c5) ∧ conf.len_size + 5 ≤ arch_width_bits conf.arch_width ⇒
  ¬is_fwd_ptr (Word h) -/
theorem NOT_is_fwd_ptr {α β : Type} [Nonempty α] [Nonempty β] (addrs : List (heap_address (word_loc β))) (ll : Nat) (tag : data_to_word_memoryProof.tag) (tt1 : List (word_loc β)) (conf : config) (h : word α) (ts : List (word_loc β)) (c5 : Prop) :
    word_payload addrs ll tag tt1 conf = (h, ts, c5) ∧
        data_to_word.recordtype.config.seldef.len_size conf + 5 ≤
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) →
      ¬is_fwd_ptr (Word h) := by
  replayed

/- HOL4: gc_move (x,[],a,n,heap,T,limit) = (x1,h1,a1,n1,heap1,T) ∧ heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
  (word_heap curr heap conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
  word_gc_move conf (word_addr conf x,n2w a,pa,curr,m,dm) = (w,i1,pa1,m1,c1) ∧
  conf.len_size + 5 ≤ arch_width_bits conf.arch_width ∧ LENGTH xs = n ⇒
  ∃xs1.
    (word_heap curr heap1 conf * word_heap pa h1 conf * word_list pa1 xs1 * frame) (fun2set (m1,dm)) ∧
    w = word_addr conf x1 ∧ heap_length heap1 = heap_length heap ∧ c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧
    pa1 = pa + bytes_in_word * n2w (heap_length h1) -/
theorem word_gc_move_thm {α : Type} [Nonempty α] (x : heap_address (word_loc α)) (a : Nat) (n : Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (limit : Nat) (x1 : heap_address (word_loc α)) (h1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a1 : Nat) (n1 : Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (curr : word α) (pa : word α) (xs : List (word_loc α)) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) (w : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    copying_gc.gc_move (x, [], a, n, heap, True, limit) = (x1, h1, a1, n1, heap1, True) ∧
        heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
          STAR (STAR (word_heap curr heap conf) (word_list pa xs)) frame (fun2set (m, dm)) ∧
            word_gc_move conf (word_addr conf x, n2w a, pa, curr, m, dm) = (w, i1, pa1, m1, c1) ∧
              data_to_word.recordtype.config.seldef.len_size conf + 5 ≤
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) ∧
                LENGTH xs = n →
      ∃ xs1,
        STAR (STAR (STAR (word_heap curr heap1 conf) (word_heap pa h1 conf)) (word_list pa1 xs1)) frame
            (fun2set (m1, dm)) ∧
          w = word_addr conf x1 ∧
            heap_length heap1 = heap_length heap ∧
              c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧ pa1 = word_add pa (word_mul bytes_in_word (n2w (heap_length h1))) := by
  replayed

/- HOL4: ∀x a n heap limit pa x1 h1 a1 n1 heap1 pa1 m m1 xs i1 c1 w frame.
    gc_move_list (x,[],a,n,heap,T,limit) = (x1,h1,a1,n1,heap1,T) ∧
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    (word_heap curr heap conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
    word_gc_move_roots conf (MAP (word_addr conf) x,n2w a,pa,curr,m,dm) = (w,i1,pa1,m1,c1) ∧
    conf.len_size + 5 ≤ arch_width_bits conf.arch_width ∧ LENGTH xs = n ⇒
    ∃xs1.
      (word_heap curr heap1 conf * word_heap pa h1 conf * word_list pa1 xs1 * frame) (fun2set (m1,dm)) ∧
      w = MAP (word_addr conf) x1 ∧ heap_length heap1 = heap_length heap ∧ c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧
      pa1 = pa + n2w (heap_length h1) * bytes_in_word -/
theorem word_gc_move_roots_thm {α : Type} [Nonempty α] (conf : config) (curr : word α) (dm : word α → Prop) (x : List (heap_address (word_loc α))) (a : Nat) (n : Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (limit : Nat) (pa : word α) (x1 : List (heap_address (word_loc α))) (h1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a1 : Nat) (n1 : Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (pa1 : word α) (m : word α → word_loc α) (m1 : word α → word_loc α) (xs : List (word_loc α)) (i1 : word α) (c1 : Prop) (w : List (word_loc α)) (frame : (word α × word_loc α → Prop) → Prop) :
    copying_gc.gc_move_list (x, [], a, n, heap, True, limit) = (x1, h1, a1, n1, heap1, True) ∧
        heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
          STAR (STAR (word_heap curr heap conf) (word_list pa xs)) frame (fun2set (m, dm)) ∧
            word_gc_move_roots conf (MAP (word_addr conf) x, n2w a, pa, curr, m, dm) = (w, i1, pa1, m1, c1) ∧
              data_to_word.recordtype.config.seldef.len_size conf + 5 ≤
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) ∧
                LENGTH xs = n →
      ∃ xs1,
        STAR (STAR (STAR (word_heap curr heap1 conf) (word_heap pa h1 conf)) (word_list pa1 xs1)) frame
            (fun2set (m1, dm)) ∧
          w = MAP (word_addr conf) x1 ∧
            heap_length heap1 = heap_length heap ∧
              c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧ pa1 = word_add pa (word_mul (n2w (heap_length h1)) bytes_in_word) := by
  replayed

/- HOL4: ∀x a n heap limit pa x1 h1 a1 n1 heap1 pa1 m m1 xs i1 c1 frame k k1.
    gc_move_list (x,[],a,n,heap,T,limit) = (x1,h1,a1,n1,heap1,T) ∧
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    word_gc_move_list conf (k,n2w (LENGTH x),n2w a,pa,curr,m,dm) = (k1,i1,pa1,m1,c1) ∧
    (word_heap curr heap conf * word_list pa xs * word_list k (MAP (word_addr conf) x) * frame) (fun2set (m,dm)) ∧
    conf.len_size + 5 ≤ arch_width_bits conf.arch_width ∧ LENGTH xs = n ∧ LENGTH x < dimword (:α) ⇒
    ∃xs1.
      (word_heap curr heap1 conf * word_heap pa h1 conf * word_list pa1 xs1 * word_list k (MAP (word_addr conf) x1) *
       frame) (fun2set (m1,dm)) ∧ heap_length heap1 = heap_length heap ∧ c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧
      k1 = k + n2w (LENGTH x) * bytes_in_word ∧ pa1 = pa + n2w (heap_length h1) * bytes_in_word -/
theorem word_gc_move_list_thm {α : Type} [Nonempty α] (conf : config) (curr : word α) (dm : word α → Prop) (x : List (heap_address (word_loc α))) (a : Nat) (n : Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (limit : Nat) (pa : word α) (x1 : List (heap_address (word_loc α))) (h1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a1 : Nat) (n1 : Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (pa1 : word α) (m : word α → word_loc α) (m1 : word α → word_loc α) (xs : List (word_loc α)) (i1 : word α) (c1 : Prop) (frame : (word α × word_loc α → Prop) → Prop) (k : word α) (k1 : word α) :
    copying_gc.gc_move_list (x, [], a, n, heap, True, limit) = (x1, h1, a1, n1, heap1, True) ∧
        heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
          word_gc_move_list conf (k, n2w (LENGTH x), n2w a, pa, curr, m, dm) = (k1, i1, pa1, m1, c1) ∧
            STAR (STAR (STAR (word_heap curr heap conf) (word_list pa xs)) (word_list k (MAP (word_addr conf) x))) frame
                (fun2set (m, dm)) ∧
              data_to_word.recordtype.config.seldef.len_size conf + 5 ≤
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) ∧
                LENGTH xs = n ∧ LENGTH x < dimword α →
      ∃ xs1,
        STAR
            (STAR (STAR (STAR (word_heap curr heap1 conf) (word_heap pa h1 conf)) (word_list pa1 xs1))
              (word_list k (MAP (word_addr conf) x1)))
            frame (fun2set (m1, dm)) ∧
          heap_length heap1 = heap_length heap ∧
            c1 ∧
              i1 = n2w a1 ∧
                n1 = LENGTH xs1 ∧
                  k1 = word_add k (word_mul (n2w (LENGTH x)) bytes_in_word) ∧
                    pa1 = word_add pa (word_mul (n2w (heap_length h1)) bytes_in_word) := by
  replayed

/- HOL4: word_payload l5 (LENGTH l5) tag r conf = (h,MAP (word_addr conf) l5,T) ∧ LENGTH xs' = LENGTH l5 ⇒
  word_payload xs' (LENGTH l5) tag r conf = (h,MAP (word_addr conf) xs',T) -/
theorem word_payload_swap {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address (word_loc β))) (tag : data_to_word_memoryProof.tag) (r : List (word_loc β)) (conf : config) (h : word α) (xs' : List (heap_address (word_loc β))) :
    word_payload l5 (LENGTH l5) tag r conf = (h, MAP (word_addr conf) l5, True) ∧ LENGTH xs' = LENGTH l5 →
      word_payload xs' (LENGTH l5) tag r conf = (h, MAP (word_addr conf) xs', True) := by
  hol4 ⟨⟩ (Cases_on tag
  \\ fs [word_payload_def]
  \\ rw_ []
  \\ fs [LENGTH_NIL])

/- HOL4: ∀h1 h2 a n heap c0 limit h11 a1 n1 heap1 i1 pa1 m1 c1 xs frame m k.
    gc_move_loop (h1,h2,a,n,heap,c0,limit) = (h11,a1,n1,heap1,T) ∧ c0 ∧
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧
    conf.len_size + 5 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
    (word_heap curr heap conf * word_heap new (h1 ++ h2) conf *
     word_list (new + n2w (heap_length (h1 ++ h2)) * bytes_in_word) xs * frame) (fun2set (m,dm)) ∧
    limit − heap_length h1 ≤ k ∧ limit = heap_length heap ∧ good_dimindex (:α) ∧
    word_gc_move_loop k conf
      (new + n2w (heap_length h1) * bytes_in_word,n2w a,new + n2w (heap_length (h1 ++ h2)) * bytes_in_word,curr,m,dm,T) =
    (i1,pa1,m1,c1) ∧ LENGTH xs = n ⇒
    ∃xs1.
      (word_heap curr heap1 conf * word_heap new h11 conf * word_list pa1 xs1 * frame) (fun2set (m1,dm)) ∧
      heap_length heap1 = heap_length heap ∧ c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧
      pa1 = new + bytes_in_word * n2w (heap_length h11) -/
theorem word_gc_move_loop_thm {α : Type} [Nonempty α] (conf : config) (curr : word α) (new : word α) (dm : word α → Prop) (h1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (h2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (n : Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (c0 : Prop) (limit : Nat) (h11 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a1 : Nat) (n1 : Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) (xs : List (word_loc α)) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (k : Nat) :
    copying_gc.gc_move_loop (h1, h2, a, n, heap, c0, limit) = (h11, a1, n1, heap1, True) ∧
        c0 ∧
          heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length heap * (dimindex α / 8) < dimword α ∧
              data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                data_to_word.recordtype.config.seldef.len_size conf + 5 < dimindex α ∧
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                    STAR
                        (STAR (STAR (word_heap curr heap conf) (word_heap new (APPEND h1 h2) conf))
                          (word_list (word_add new (word_mul (n2w (heap_length (APPEND h1 h2))) bytes_in_word)) xs))
                        frame (fun2set (m, dm)) ∧
                      limit - heap_length h1 ≤ k ∧
                        limit = heap_length heap ∧
                          good_dimindex α ∧
                            word_gc_move_loop k conf
                                  (word_add new (word_mul (n2w (heap_length h1)) bytes_in_word), n2w a,
                                    word_add new (word_mul (n2w (heap_length (APPEND h1 h2))) bytes_in_word), curr, m, dm,
                                    True) =
                                (i1, pa1, m1, c1) ∧
                              LENGTH xs = n →
      ∃ xs1,
        STAR (STAR (STAR (word_heap curr heap1 conf) (word_heap new h11 conf)) (word_list pa1 xs1)) frame
            (fun2set (m1, dm)) ∧
          heap_length heap1 = heap_length heap ∧
            c1 ∧ i1 = n2w a1 ∧ n1 = LENGTH xs1 ∧ pa1 = word_add new (word_mul bytes_in_word (n2w (heap_length h11))) := by
  replayed

/- HOL4: full_gc (roots,heap,limit) = (roots1,heap1,a1,T) ∧ heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
  heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧
  conf.len_size + 5 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
  (word_heap curr heap conf * word_heap new (heap_expand limit) conf * frame) (fun2set (m,dm)) ∧
  limit = heap_length heap ∧ good_dimindex (:α) ∧
  word_full_gc conf (MAP (word_addr conf) roots,new,curr,m,dm) = (rs1,i1,pa1,m1,c1) ⇒
  (word_heap new (heap1 ++ heap_expand (limit − a1)) conf * word_heap curr (heap_expand limit) conf * frame)
    (fun2set (m1,dm)) ∧ c1 ∧ i1 = n2w a1 ∧ rs1 = MAP (word_addr conf) roots1 ∧ pa1 = new + bytes_in_word * n2w a1 -/
theorem word_full_gc_thm {α : Type} [Nonempty α] (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (limit : Nat) (roots1 : List (heap_address (word_loc α))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a1 : Nat) (conf : config) (curr : word α) (new : word α) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) (rs1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    full_gc (roots, heap, limit) = (roots1, heap1, a1, True) ∧
        heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
          heap_length heap * (dimindex α / 8) < dimword α ∧
            data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
              data_to_word.recordtype.config.seldef.len_size conf + 5 < dimindex α ∧
                arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                  STAR (STAR (word_heap curr heap conf) (word_heap new (heap_expand limit) conf)) frame
                      (fun2set (m, dm)) ∧
                    limit = heap_length heap ∧
                      good_dimindex α ∧
                        word_full_gc conf (MAP (word_addr conf) roots, new, curr, m, dm) = (rs1, i1, pa1, m1, c1) →
      STAR (STAR (word_heap new (APPEND heap1 (heap_expand (limit - a1))) conf) (word_heap curr (heap_expand limit) conf))
          frame (fun2set (m1, dm)) ∧
        c1 ∧ i1 = n2w a1 ∧ rs1 = MAP (word_addr conf) roots1 ∧ pa1 = word_add new (word_mul bytes_in_word (n2w a1)) := by
  replayed

/- HOL4: ∀vs ws f. LIST_REL (λv w. f v = w) vs ws ⇔ ws = MAP f vs -/
theorem LIST_REL_EQ_MAP {α β : Type} [Nonempty α] [Nonempty β] (vs : List α) (ws : List β) (f : α → β) :
    LIST_REL (fun v w => f v = w) vs ws = (ws = MAP f vs) := by
  replayed

/- HOL4: full_gc (xs,heap,limit) = (t,heap2,n,T) ⇒ n ≤ limit ∧ limit = heap_length heap -/
theorem full_gc_IMP {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) (t : List (heap_address α)) (heap2 : List (heap_element α β)) (n : Nat) :
    full_gc (xs, heap, limit) = (t, heap2, n, True) → n ≤ limit ∧ limit = heap_length heap := by
  hol4 ⟨⟩ (fs [full_gc_def]
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rw_ []
  \\ fs [])

/- HOL4: good_dimindex (:α) ⇒ (is_ref_header w ⇔ ¬w ' 2 ∧ w ' 3) -/
theorem is_ref_header_alt {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → is_ref_header w = (¬fcp_index w 2 ∧ fcp_index w 3) := by
  replayed

/- HOL4: i < k ⇒ (BIT i (a * 2 ** k + b) ⇔ BIT i b) -/
theorem BIT_add_shift (i : Nat) (k : Nat) (a : Nat) (b : Nat) : i < k → BIT i (a * 2 ^ k + b) = BIT i b := by
  replayed

/- HOL4: i < 4 ∧ conf.len_size + 6 < arch_width_bits conf.arch_width ⇒ (BIT i (make_header conf tag len) ⇔ BIT i (tag * 4 + 3)) -/
theorem header_bit_low (i : Nat) (conf : config) (tag : Nat) (len : Nat) :
    i < 4 ∧
        data_to_word.recordtype.config.seldef.len_size conf + 6 <
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) →
      BIT i (make_header conf tag len) = BIT i (tag * 4 + 3) := by
  replayed

/- HOL4: i < 4 ∧ conf.len_size + 6 < arch_width_bits conf.arch_width ⇒ (BIT i (make_byte_header conf b len) ⇔ BIT i (if b then 7 else 23)) -/
theorem byte_header_bit_low (i : Nat) (conf : config) (b : Prop) (len : Nat) :
    i < 4 ∧
        data_to_word.recordtype.config.seldef.len_size conf + 6 <
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) →
      BIT i (make_byte_header conf b len) = BIT i (if b then 7 else 23) := by
  replayed

/- HOL4: (BIT 2 (tag * 4 + 3) ⇔ ODD tag) ∧ (BIT 3 (tag * 4 + 3) ⇔ BIT 1 tag) -/
theorem header_tag_bits (tag : Nat) : BIT 2 (tag * 4 + 3) = ODD tag ∧ BIT 3 (tag * 4 + 3) = BIT 1 tag := by
  hol4 ⟨⟩ (hol_have (tag * 4 + 3 = 2 * (2 * tag + 1) + 1) by_ decide_tac
  \\ pop_assum rewrite_with
  \\ simp_ [bit.BIT_TIMES2_1, bit.BIT_TIMES2, bit.BIT0_ODD])

/- HOL4: ¬BIT 1 (4 * n) -/
theorem BIT1_4 (n : Nat) : ¬BIT 1 (4 * n) := by
  hol4 ⟨⟩ (hol_have (4 * n = 2 * (2 * n)) by_ decide_tac
  \\ pop_assum rewrite_with
  \\ simp_ [bit.BIT_TIMES2, bit.BIT0_ODD, ODD_MULT])

/- HOL4: word_payload addrs ll tt0 tt1 conf = (h,ts,c5) ∧ good_dimindex (:α) ∧ conf.len_size + 6 < dimindex (:α) ∧
  arch_width_bits conf.arch_width = dimindex (:α) ⇒
  (is_ref_header h ⇔ isMutTag tt0) -/
theorem is_ref_header_thm {α β : Type} [Nonempty α] [Nonempty β] (addrs : List (heap_address (word_loc β))) (ll : Nat) (tt0 : tag) (tt1 : List (word_loc β)) (conf : config) (h : word α) (ts : List (word_loc β)) (c5 : Prop) :
    word_payload addrs ll tt0 tt1 conf = (h, ts, c5) ∧
        good_dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      is_ref_header h = isMutTag tt0 := by
  replayed

/- HOL4: gc_move gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧
  heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
  conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
  (word_heap curr s.heap conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
  word_gen_gc_move conf (word_addr conf x,n2w s.a,pa,n2w (s.a + s.n),pa + bytes_in_word * n2w s.n,curr,m,dm) =
  (w,i1,pa1,ib1,pb1,m1,c1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ∧
  EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ⇒
  ∃xs1.
    (word_heap curr s1.heap conf * word_heap pa s1.h2 conf * word_heap pb1 s1.r4 conf * word_list pa1 xs1 * frame)
      (fun2set (m1,dm)) ∧ w = word_addr conf x1 ∧ heap_length s1.heap = heap_length s.heap ∧ c1 ∧ i1 = n2w s1.a ∧
    ib1 = n2w (s1.a + s1.n) ∧ s1.n = LENGTH xs1 ∧ s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧
    pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) ∧ pb1 = pa1 + bytes_in_word * n2w s1.n ∧
    EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_move_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (x : heap_address (word_loc α)) (x1 : heap_address (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (conf : config) (curr : word α) (pa : word α) (xs : List (word_loc α)) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) (w : word_loc α) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    gen_gc.gc_move gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                      STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf) (word_list pa xs))
                          frame (fun2set (m, dm)) ∧
                        word_gen_gc_move conf
                              (word_addr conf x, n2w (gc_shared.recordtype.gc_state.seldef.a s), pa,
                                n2w (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                                word_add pa (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s))),
                                curr, m, dm) =
                            (w, i1, pa1, ib1, pb1, m1, c1) ∧
                          LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                            good_dimindex α ∧
                              EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                (APPEND
                                  (APPEND
                                    (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                      (gc_shared.recordtype.gc_state.seldef.r3 s))
                                    (gc_shared.recordtype.gc_state.seldef.r2 s))
                                  (gc_shared.recordtype.gc_state.seldef.r1 s)) →
      ∃ xs1,
        STAR
            (STAR
              (STAR
                (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf)
                  (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
                (word_heap pb1 (gc_shared.recordtype.gc_state.seldef.r4 s1) conf))
              (word_list pa1 xs1))
            frame (fun2set (m1, dm)) ∧
          w = word_addr conf x1 ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              c1 ∧
                i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                  ib1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                    gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                      gc_shared.recordtype.gc_state.seldef.n s =
                          heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                              gc_shared.recordtype.gc_state.seldef.n s1 +
                            heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                        pa1 =
                            word_add pa
                              (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) ∧
                          pb1 = word_add pa1 (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                            EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀x s y t.
    gc_move gen_conf s x = (y,t) ∧ t.ok ⇒
    (let
       (y,s1) = gc_move gen_conf (s with <|h2 := []; r4 := []|>) x
     in
       (y,s1 with <|h2 := s.h2 ++ s1.h2; r4 := s1.r4 ++ s.r4|>)) = (y,t) -/
theorem gc_move_with_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (x : heap_address α) (s : gc_state α β) (y : heap_address α) (t : gc_state α β) :
    gen_gc.gc_move gen_conf s x = (y, t) ∧ gc_shared.recordtype.gc_state.seldef.ok t →
      (let (y, s1) :=
          gen_gc.gc_move gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K []) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
            x;
        (y,
          gc_shared.recordtype.gc_state.seldef.h2_fupd
            (K (APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) (gc_shared.recordtype.gc_state.seldef.h2 s1)))
            (gc_shared.recordtype.gc_state.seldef.r4_fupd
              (K (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1) (gc_shared.recordtype.gc_state.seldef.r4 s)))
              s1))) =
        (y, t) := by
  replayed

/- HOL4: ∀x s y t h2 r4 y1 t1.
    gc_move gen_conf s x = (y1,t1) ∧ t1.ok ⇒
    ∃x1 x2.
      t1.h2 = s.h2 ++ x1 ∧ t1.r4 = x2 ++ s.r4 ∧
      gc_move gen_conf (s with <|h2 := []; r4 := []|>) x = (y1,t1 with <|h2 := x1; r4 := x2|>) -/
theorem gc_move_with_NIL_LEMMA {α β γ δ ε φ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] (gen_conf : gen_gc_conf β) (x : heap_address α) (s : gc_state α β) (y : γ) (t : δ) (h2 : ε) (r4 : φ) (y1 : heap_address α) (t1 : gc_state α β) :
    gen_gc.gc_move gen_conf s x = (y1, t1) ∧ gc_shared.recordtype.gc_state.seldef.ok t1 →
      ∃ x1 x2,
        gc_shared.recordtype.gc_state.seldef.h2 t1 = APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) x1 ∧
          gc_shared.recordtype.gc_state.seldef.r4 t1 = APPEND x2 (gc_shared.recordtype.gc_state.seldef.r4 s) ∧
            gen_gc.gc_move gen_conf
                (gc_shared.recordtype.gc_state.seldef.h2_fupd (K [])
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
                x =
              (y1,
                gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1)
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1)) := by
  hol4 ⟨x s y t h2 r4 y1 t1⟩ (Cases
  \\ fs [gen_gc.gc_move_def]
  \\ rw_ []
  \\ CASE_TAC
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality]
  \\ CASE_TAC
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality]
  \\ CASE_TAC
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality]
  \\ rpt (pairarg_tac
   \\ fs [])
  \\ rveq
  \\ fs [])

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move gen_conf s x = (y1,t1) ∧ gc_move gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒ y1 = y2 ∧ ∃x1 x2. t2 = t1 with <|h2 := x1; r4 := x2|> -/
theorem gc_move_list_ok_irr0 {β α : Type} [Nonempty β] [Nonempty α] (gen_conf : gen_gc_conf β) (x : heap_address α) (s : gc_state α β) (y1 : heap_address α) (y2 : heap_address α) (t1 : gc_state α β) (t2 : gc_state α β) (h2 : List (heap_element α β)) (r4 : List (heap_element α β)) :
    gen_gc.gc_move gen_conf s x = (y1, t1) ∧
        gen_gc.gc_move gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
            x =
          (y2, t2) →
      y1 = y2 ∧
        ∃ x1 x2,
          t2 =
            gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1) := by
  replayed

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move_list gen_conf s x = (y1,t1) ∧ t1.ok ∧ gc_move_list gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒
    t2.ok -/
theorem gc_move_list_ok_irr {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (x : List (heap_address α)) (s : gc_state α β) (y1 : List (heap_address α)) (y2 : List (heap_address α)) (t1 : gc_state α β) (t2 : gc_state α β) (h2 : List (heap_element α β)) (r4 : List (heap_element α β)) :
    gen_gc.gc_move_list gen_conf s x = (y1, t1) ∧
        gc_shared.recordtype.gc_state.seldef.ok t1 ∧
          gen_gc.gc_move_list gen_conf
              (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2)
                (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
              x =
            (y2, t2) →
      gc_shared.recordtype.gc_state.seldef.ok t2 := by
  replayed

/- HOL4: ∀x s y1 t1.
    gc_move_list gen_conf s x = (y1,t1) ∧ t1.ok ⇒
    ∃x1 x2.
      t1.h2 = s.h2 ++ x1 ∧ t1.r4 = x2 ++ s.r4 ∧
      gc_move_list gen_conf (s with <|h2 := []; r4 := []|>) x = (y1,t1 with <|h2 := x1; r4 := x2|>) -/
theorem gc_move_list_with_NIL_LEMMA {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (x : List (heap_address α)) (s : gc_state α β) (y1 : List (heap_address α)) (t1 : gc_state α β) :
    gen_gc.gc_move_list gen_conf s x = (y1, t1) ∧ gc_shared.recordtype.gc_state.seldef.ok t1 →
      ∃ x1 x2,
        gc_shared.recordtype.gc_state.seldef.h2 t1 = APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) x1 ∧
          gc_shared.recordtype.gc_state.seldef.r4 t1 = APPEND x2 (gc_shared.recordtype.gc_state.seldef.r4 s) ∧
            gen_gc.gc_move_list gen_conf
                (gc_shared.recordtype.gc_state.seldef.h2_fupd (K [])
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
                x =
              (y1,
                gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1)
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1)) := by
  replayed

/- HOL4: ∀x s y t.
    gc_move_list gen_conf s x = (y,t) ∧ t.ok ⇒
    (let
       (y,s1) = gc_move_list gen_conf (s with <|h2 := []; r4 := []|>) x
     in
       (y,s1 with <|h2 := s.h2 ++ s1.h2; r4 := s1.r4 ++ s.r4|>)) = (y,t) -/
theorem gc_move_list_with_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (x : List (heap_address α)) (s : gc_state α β) (y : List (heap_address α)) (t : gc_state α β) :
    gen_gc.gc_move_list gen_conf s x = (y, t) ∧ gc_shared.recordtype.gc_state.seldef.ok t →
      (let (y, s1) :=
          gen_gc.gc_move_list gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K []) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
            x;
        (y,
          gc_shared.recordtype.gc_state.seldef.h2_fupd
            (K (APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) (gc_shared.recordtype.gc_state.seldef.h2 s1)))
            (gc_shared.recordtype.gc_state.seldef.r4_fupd
              (K (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1) (gc_shared.recordtype.gc_state.seldef.r4 s)))
              s1))) =
        (y, t) := by
  hol4 ⟨x s y t⟩ (rw_ []
  \\ drule gc_move_list_with_NIL_LEMMA
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality])

/- HOL4: ∀x xs x1 w s1 s pb1 pa1 pa m1 m ib1 i1 frame dm curr c1.
    gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧
    heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
    (word_heap curr s.heap conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
    word_gen_gc_move_roots conf
      (MAP (word_addr conf) x,n2w s.a,pa,n2w (s.a + s.n),pa + bytes_in_word * n2w s.n,curr,m,dm) =
    (w,i1,pa1,ib1,pb1,m1,c1) ∧ EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧
    good_dimindex (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap pa s1.h2 conf * word_heap pb1 s1.r4 conf * word_list pa1 xs1 * frame)
        (fun2set (m1,dm)) ∧ w = MAP (word_addr conf) x1 ∧ heap_length s1.heap = heap_length s.heap ∧ c1 ∧
      i1 = n2w s1.a ∧ ib1 = n2w (s1.a + s1.n) ∧ s1.n = LENGTH xs1 ∧ s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧
      pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) ∧ pb1 = pa1 + bytes_in_word * n2w s1.n ∧
      EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_move_roots_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (x : List (heap_address (word_loc α))) (xs : List (word_loc α)) (x1 : List (heap_address (word_loc α))) (w : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (pa : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (dm : word α → Prop) (curr : word α) (c1 : Prop) :
    gen_gc.gc_move_list gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                      STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf) (word_list pa xs))
                          frame (fun2set (m, dm)) ∧
                        word_gen_gc_move_roots conf
                              (MAP (word_addr conf) x, n2w (gc_shared.recordtype.gc_state.seldef.a s), pa,
                                n2w (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                                word_add pa (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s))),
                                curr, m, dm) =
                            (w, i1, pa1, ib1, pb1, m1, c1) ∧
                          EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s))
                                (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                            LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧ good_dimindex α →
      ∃ xs1,
        STAR
            (STAR
              (STAR
                (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf)
                  (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
                (word_heap pb1 (gc_shared.recordtype.gc_state.seldef.r4 s1) conf))
              (word_list pa1 xs1))
            frame (fun2set (m1, dm)) ∧
          w = MAP (word_addr conf) x1 ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              c1 ∧
                i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                  ib1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                    gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                      gc_shared.recordtype.gc_state.seldef.n s =
                          heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                              gc_shared.recordtype.gc_state.seldef.n s1 +
                            heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                        pa1 =
                            word_add pa
                              (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) ∧
                          pb1 = word_add pa1 (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                            EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀x xs x1 s1 s pb1 pa1 pa m1 m ib1 i1 frame dm curr c1 k k1.
    gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧
    heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
    (word_heap curr s.heap conf * word_list pa xs * word_list k (MAP (word_addr conf) x) * frame) (fun2set (m,dm)) ∧
    word_gen_gc_move_list conf (k,n2w (LENGTH x),n2w s.a,pa,n2w (s.a + s.n),pa + bytes_in_word * n2w s.n,curr,m,dm) =
    (k1,i1,pa1,ib1,pb1,m1,c1) ∧ EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧
    good_dimindex (:α) ∧ LENGTH x < dimword (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap pa s1.h2 conf * word_heap pb1 s1.r4 conf * word_list pa1 xs1 *
       word_list k (MAP (word_addr conf) x1) * frame) (fun2set (m1,dm)) ∧ heap_length s1.heap = heap_length s.heap ∧
      c1 ∧ i1 = n2w s1.a ∧ ib1 = n2w (s1.a + s1.n) ∧ s1.n = LENGTH xs1 ∧
      s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧ k1 = k + n2w (LENGTH x) * bytes_in_word ∧
      pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) ∧ pb1 = pa1 + bytes_in_word * n2w s1.n ∧
      EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_move_list_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (x : List (heap_address (word_loc α))) (xs : List (word_loc α)) (x1 : List (heap_address (word_loc α))) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (pa : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (dm : word α → Prop) (curr : word α) (c1 : Prop) (k : word α) (k1 : word α) :
    gen_gc.gc_move_list gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                      STAR
                          (STAR
                            (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf) (word_list pa xs))
                            (word_list k (MAP (word_addr conf) x)))
                          frame (fun2set (m, dm)) ∧
                        word_gen_gc_move_list conf
                              (k, n2w (LENGTH x), n2w (gc_shared.recordtype.gc_state.seldef.a s), pa,
                                n2w (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                                word_add pa (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s))),
                                curr, m, dm) =
                            (k1, i1, pa1, ib1, pb1, m1, c1) ∧
                          EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s))
                                (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                            LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                              good_dimindex α ∧ LENGTH x < dimword α →
      ∃ xs1,
        STAR
            (STAR
              (STAR
                (STAR
                  (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf)
                    (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
                  (word_heap pb1 (gc_shared.recordtype.gc_state.seldef.r4 s1) conf))
                (word_list pa1 xs1))
              (word_list k (MAP (word_addr conf) x1)))
            frame (fun2set (m1, dm)) ∧
          heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
            c1 ∧
              i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                ib1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                  gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                    gc_shared.recordtype.gc_state.seldef.n s =
                        heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                            gc_shared.recordtype.gc_state.seldef.n s1 +
                          heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                      k1 = word_add k (word_mul (n2w (LENGTH x)) bytes_in_word) ∧
                        pa1 =
                            word_add pa
                              (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) ∧
                          pb1 = word_add pa1 (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                            EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀l s xs' s'. gc_move gen_conf s l = (xs',s') ⇒ s'.h1 = s.h1 ∧ s'.r1 = s.r1 ∧ s'.r2 = s.r2 ∧ s'.r3 = s.r3 -/
theorem gc_move_const {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (l : heap_address α) (s : gc_state α β) (xs' : heap_address α) (s' : gc_state α β) :
    gen_gc.gc_move gen_conf s l = (xs', s') →
      gc_shared.recordtype.gc_state.seldef.h1 s' = gc_shared.recordtype.gc_state.seldef.h1 s ∧
        gc_shared.recordtype.gc_state.seldef.r1 s' = gc_shared.recordtype.gc_state.seldef.r1 s ∧
          gc_shared.recordtype.gc_state.seldef.r2 s' = gc_shared.recordtype.gc_state.seldef.r2 s ∧
            gc_shared.recordtype.gc_state.seldef.r3 s' = gc_shared.recordtype.gc_state.seldef.r3 s := by
  hol4 ⟨l s xs' s'⟩ (Cases
  \\ fs [gen_gc.gc_move_def]
  \\ rpt gen_tac
  \\ CASE_TAC
  \\ TRY (rw_ []
   \\ fs []
   \\ fail)
  \\ CASE_TAC
  \\ TRY (rw_ []
   \\ fs []
   \\ fail)
  \\ CASE_TAC
  \\ TRY (rw_ []
   \\ fs []
   \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ rpt strip_tac
  \\ rveq
  \\ fs [])

/- HOL4: ∀l s xs' s'. gc_move_list gen_conf s l = (xs',s') ⇒ s'.h1 = s.h1 ∧ s'.r1 = s.r1 ∧ s'.r2 = s.r2 ∧ s'.r3 = s.r3 -/
theorem gc_move_list_const {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (l : List (heap_address α)) (s : gc_state α β) (xs' : List (heap_address α)) (s' : gc_state α β) :
    gen_gc.gc_move_list gen_conf s l = (xs', s') →
      gc_shared.recordtype.gc_state.seldef.h1 s' = gc_shared.recordtype.gc_state.seldef.h1 s ∧
        gc_shared.recordtype.gc_state.seldef.r1 s' = gc_shared.recordtype.gc_state.seldef.r1 s ∧
          gc_shared.recordtype.gc_state.seldef.r2 s' = gc_shared.recordtype.gc_state.seldef.r2 s ∧
            gc_shared.recordtype.gc_state.seldef.r3 s' = gc_shared.recordtype.gc_state.seldef.r3 s := by
  hol4 ⟨l s xs' s'⟩ (Induct
  \\ fs [gen_gc.gc_move_list_def]
  \\ rpt gen_tac
  \\ rpt (pairarg_tac
   \\ fs [])
  \\ fs []
  \\ imp_res_tac gc_move_const
  \\ res_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs [])

/- HOL4: ∀gen_conf s s'. gc_move_data gen_conf s = s' ⇒ s'.r1 = s.r1 ∧ s'.r2 = s.r2 ∧ s'.r3 = s.r3 -/
theorem gc_move_data_const {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf α) (s : gc_state β α) (s' : gc_state β α) :
    gen_gc.gc_move_data gen_conf s = s' →
      gc_shared.recordtype.gc_state.seldef.r1 s' = gc_shared.recordtype.gc_state.seldef.r1 s ∧
        gc_shared.recordtype.gc_state.seldef.r2 s' = gc_shared.recordtype.gc_state.seldef.r2 s ∧
          gc_shared.recordtype.gc_state.seldef.r3 s' = gc_shared.recordtype.gc_state.seldef.r3 s := by
  hol4 ⟨gen_conf s s'⟩ (recInduct gen_gc.gc_move_data_ind
  \\ rpt ((first | (gen_tac) | (disch_then assume_tac)))
  \\ pop_mp
  \\ once_rewrite_tac [gen_gc.gc_move_data_def]
  \\ CASE_TAC
  \\ fs []
  \\ CASE_TAC
  \\ fs []
  \\ TRY (strip_tac
   \\ rveq
   \\ fs []
   \\ fail)
  \\ CASE_TAC
  \\ fs []
  \\ TRY (strip_tac
   \\ rveq
   \\ fs []
   \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ rfs []
  \\ imp_res_tac gc_move_list_const
  \\ fs [])

/- HOL4: ∀gen_conf s s'. gc_move_refs gen_conf s = s' ⇒ s'.h1 = s.h1 -/
theorem gc_move_refs_const {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf α) (s : gc_state β α) (s' : gc_state β α) :
    gc_move_refs gen_conf s = s' → gc_shared.recordtype.gc_state.seldef.h1 s' = gc_shared.recordtype.gc_state.seldef.h1 s := by
  hol4 ⟨gen_conf s s'⟩ (recInduct gen_gc.gc_move_refs_ind
  \\ rpt ((first | (gen_tac) | (disch_then assume_tac)))
  \\ pop_mp
  \\ once_rewrite_tac [gen_gc.gc_move_refs_def]
  \\ CASE_TAC
  \\ fs []
  \\ TRY (strip_tac
   \\ rveq
   \\ fs []
   \\ fail)
  \\ CASE_TAC
  \\ fs []
  \\ TRY (strip_tac
   \\ rveq
   \\ fs []
   \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ rfs []
  \\ imp_res_tac gc_move_list_const
  \\ fs [])

/- HOL4: ∀hs n k a ok heap. gc_forward_ptr n hs k a ok = (heap,T) ⇒ heap_length heap = heap_length hs ∧ ok -/
theorem heap_length_gc_forward_ptr {α β : Type} [Nonempty α] [Nonempty β] (hs : List (heap_element α β)) (n : Nat) (k : Nat) (a : α) (ok : Prop) (heap : List (heap_element α β)) :
    gc_forward_ptr n hs k a ok = (heap, True) → heap_length heap = heap_length hs ∧ ok := by
  replayed

/- HOL4: ∀l s l1 s1. gc_move gen_conf s l = (l1,s1) ∧ s1.ok ∧ len_inv s ⇒ len_inv s1 -/
theorem gc_move_thm {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (l : heap_address α) (s : gc_state α β) (l1 : heap_address α) (s1 : gc_state α β) :
    gen_gc.gc_move gen_conf s l = (l1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 ∧ len_inv s → len_inv s1 := by
  replayed

/- HOL4: ∀l s l1 s1. gc_move_list gen_conf s l = (l1,s1) ∧ s1.ok ∧ len_inv s ⇒ len_inv s1 -/
theorem gc_move_list_thm {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_conf β) (l : List (heap_address α)) (s : gc_state α β) (l1 : List (heap_address α)) (s1 : gc_state α β) :
    gen_gc.gc_move_list gen_conf s l = (l1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 ∧ len_inv s → len_inv s1 := by
  hol4 ⟨l s l1 s1⟩ (Induct
  \\ fs [gen_gc.gc_move_list_def]
  \\ rpt gen_tac
  \\ rpt (pairarg_tac
   \\ fs [])
  \\ fs []
  \\ imp_res_tac gc_move_const
  \\ res_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ drule gen_gc.gc_move_list_ok
  \\ fs []
  \\ strip_tac
  \\ imp_res_tac gc_move_thm
  \\ fs [])

/- HOL4: (word_list curr hs * frame) (fun2set (m,dm)) ∧ good_dimindex (:α) ⇒ LENGTH hs ≤ dimword (:α) DIV (dimindex (:α) DIV 8) -/
theorem word_list_IMP_limit {α β : Type} [Nonempty α] [Nonempty β] (curr : word α) (hs : List β) (frame : (word α × β → Prop) → Prop) (m : word α → β) (dm : word α → Prop) :
    STAR (word_list curr hs) frame (fun2set (m, dm)) ∧ good_dimindex α → LENGTH hs ≤ dimword α / (dimindex α / 8) := by
  replayed

/- HOL4: ∀hs curr frame.
    (word_el curr hs conf * frame) (fun2set (m,dm)) ⇒
    ∃xs.
      (word_list curr xs * frame) (fun2set (m,dm)) ∧ el_length hs = LENGTH xs ∧
      ∀frame1 curr1 m1.
        (word_list curr1 xs * frame1) (fun2set (m1,dm)) ⇒ (word_el curr1 hs conf * frame1) (fun2set (m1,dm)) -/
theorem word_el_eq_word_list {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (m : word α → word_loc β) (dm : word α → Prop) (hs : heap_element (word_loc β) (tag × List (word_loc β))) (curr : word α) (frame : (word α × word_loc β → Prop) → Prop) :
    STAR (word_el curr hs conf) frame (fun2set (m, dm)) →
      ∃ xs,
        STAR (word_list curr xs) frame (fun2set (m, dm)) ∧
          el_length hs = LENGTH xs ∧
            ∀ (frame1 : (word α × word_loc β → Prop) → Prop) (curr1 : word α) (m1 : word α → word_loc β),
              STAR (word_list curr1 xs) frame1 (fun2set (m1, dm)) → STAR (word_el curr1 hs conf) frame1 (fun2set (m1, dm)) := by
  replayed

/- HOL4: ∀hs curr frame.
    (word_heap curr hs conf * frame) (fun2set (m,dm)) ⇒
    ∃xs.
      (word_list curr xs * frame) (fun2set (m,dm)) ∧ heap_length hs = LENGTH xs ∧
      ∀curr1 frame1 m1.
        (word_list curr1 xs * frame1) (fun2set (m1,dm)) ⇒ (word_heap curr1 hs conf * frame1) (fun2set (m1,dm)) -/
theorem word_heap_eq_word_list_strong {α : Type} [Nonempty α] (conf : config) (m : word α → word_loc α) (dm : word α → Prop) (hs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (curr : word α) (frame : (word α × word_loc α → Prop) → Prop) :
    STAR (word_heap curr hs conf) frame (fun2set (m, dm)) →
      ∃ xs,
        STAR (word_list curr xs) frame (fun2set (m, dm)) ∧
          heap_length hs = LENGTH xs ∧
            ∀ (curr1 : word α) (frame1 : (word α × word_loc α → Prop) → Prop) (m1 : word α → word_loc α),
              STAR (word_list curr1 xs) frame1 (fun2set (m1, dm)) →
                STAR (word_heap curr1 hs conf) frame1 (fun2set (m1, dm)) := by
  replayed

/- HOL4: ∀hs curr frame.
    (word_heap curr hs conf * frame) (fun2set (m,dm)) ⇒
    ∃xs. (word_list curr xs * frame) (fun2set (m,dm)) ∧ heap_length hs = LENGTH xs -/
theorem word_heap_eq_word_list {α : Type} [Nonempty α] (conf : config) (m : word α → word_loc α) (dm : word α → Prop) (hs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (curr : word α) (frame : (word α × word_loc α → Prop) → Prop) :
    STAR (word_heap curr hs conf) frame (fun2set (m, dm)) →
      ∃ xs, STAR (word_list curr xs) frame (fun2set (m, dm)) ∧ heap_length hs = LENGTH xs := by
  hol4 ⟨hs curr frame⟩ (metis_tac [word_heap_eq_word_list_strong])

/- HOL4: (word_heap curr hs conf * frame) (fun2set (m,dm)) ∧ good_dimindex (:α) ⇒
  heap_length hs ≤ dimword (:α) DIV (dimindex (:α) DIV 8) -/
theorem word_heap_IMP_limit {α : Type} [Nonempty α] (curr : word α) (hs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) :
    STAR (word_heap curr hs conf) frame (fun2set (m, dm)) ∧ good_dimindex α →
      heap_length hs ≤ dimword α / (dimindex α / 8) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule word_heap_eq_word_list
  \\ strip_tac
  \\ drule word_list_IMP_limit
  \\ fs [])

/- HOL4: ∀x1 x2 x3.
    word_payload ys l t qs conf = (x1,x2,x3) ∧ isMutTag t ⇒
    x1 = n2w (make_header conf (muttag_header t) (LENGTH ys)) ∧ x2 = MAP (word_addr conf) ys ∧
    (x3 ⇔ qs = [] ∧ LENGTH ys = l ∧ (t ≠ RefTag ⇒ l = 1)) -/
theorem isMutTag_word_payload_IMP {α β : Type} [Nonempty α] [Nonempty β] (ys : List (heap_address (word_loc β))) (l : Nat) (t : tag) (qs : List (word_loc β)) (conf : config) (x1 : word α) (x2 : List (word_loc β)) (x3 : Prop) :
    word_payload ys l t qs conf = (x1, x2, x3) ∧ isMutTag t →
      x1 = n2w (make_header conf (muttag_header t) (LENGTH ys)) ∧
        x2 = MAP (word_addr conf) ys ∧ x3 = (qs = [] ∧ LENGTH ys = l ∧ (¬t = tag.RefTag → l = 1)) := by
  hol4 ⟨x1 x2 x3⟩ (rw_ [isMutTag_def, muttag_header_def]
  \\ fs [word_payload_def, CONJ_ss, muttag_header_def])

/- HOL4: ∀k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1 p1.
    gc_move_refs gen_conf s = s1 ∧ s1.ok ∧ heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ∧
    word_gen_gc_move_refs conf k
      (p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2 ++ s.r4 ++ s.r3) + LENGTH xs),
       p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2 ++ s.r4 ++ s.r3 ++ s.r2) + LENGTH xs),n2w s.a,
       p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2)),n2w (s.a + s.n),
       p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2) + s.n),curr,m,dm) = (p1,i1,pa1,ib1,pb1,m1,c1) ∧
    LENGTH s.r2 ≤ k ∧ len_inv s ∧ (word_heap curr s.heap conf * word_heap_parts conf p s xs * frame) (fun2set (m,dm)) ∧
    EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap_parts conf p s1 xs1 * frame) (fun2set (m1,dm)) ∧ s1.r3 = [] ∧
      s1.r2 = [] ∧ heap_length s1.heap = heap_length s.heap ∧ c1 ∧ i1 = n2w s1.a ∧ ib1 = n2w (s1.a + s1.n) ∧
      s1.n = LENGTH xs1 ∧ heap_length s.h2 + s.n + heap_length s.r4 = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧
      pa1 = p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2)) ∧
      pb1 = p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2) + s1.n) ∧
      p1 = p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2 ++ s.r4 ++ s.r3 ++ s.r2) + LENGTH xs) ∧ len_inv s1 ∧
      EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_move_refs_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (p : word α) (k : Nat) (s : gc_state (word_loc α) (tag × List (word_loc α))) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (xs : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) (p1 : word α) :
    gc_move_refs gen_conf s = s1 ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
              (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                    word_gen_gc_move_refs conf k
                          (word_add p
                              (word_mul bytes_in_word
                                (n2w
                                  (heap_length
                                      (APPEND
                                        (APPEND
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s))
                                          (gc_shared.recordtype.gc_state.seldef.r4 s))
                                        (gc_shared.recordtype.gc_state.seldef.r3 s)) +
                                    LENGTH xs))),
                            word_add p
                              (word_mul bytes_in_word
                                (n2w
                                  (heap_length
                                      (APPEND
                                        (APPEND
                                          (APPEND
                                            (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                              (gc_shared.recordtype.gc_state.seldef.h2 s))
                                            (gc_shared.recordtype.gc_state.seldef.r4 s))
                                          (gc_shared.recordtype.gc_state.seldef.r3 s))
                                        (gc_shared.recordtype.gc_state.seldef.r2 s)) +
                                    LENGTH xs))),
                            n2w (gc_shared.recordtype.gc_state.seldef.a s),
                            word_add p
                              (word_mul bytes_in_word
                                (n2w
                                  (heap_length
                                    (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                      (gc_shared.recordtype.gc_state.seldef.h2 s))))),
                            n2w (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                            word_add p
                              (word_mul bytes_in_word
                                (n2w
                                  (heap_length
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                        (gc_shared.recordtype.gc_state.seldef.h2 s)) +
                                    gc_shared.recordtype.gc_state.seldef.n s))),
                            curr, m, dm) =
                        (p1, i1, pa1, ib1, pb1, m1, c1) ∧
                      LENGTH (gc_shared.recordtype.gc_state.seldef.r2 s) ≤ k ∧
                        len_inv s ∧
                          STAR
                              (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf)
                                (word_heap_parts conf p s xs))
                              frame (fun2set (m, dm)) ∧
                            EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                (APPEND
                                  (APPEND
                                    (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                      (gc_shared.recordtype.gc_state.seldef.r3 s))
                                    (gc_shared.recordtype.gc_state.seldef.r2 s))
                                  (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                              LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧ good_dimindex α →
      ∃ xs1,
        STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf) (word_heap_parts conf p s1 xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.r3 s1 = [] ∧
            gc_shared.recordtype.gc_state.seldef.r2 s1 = [] ∧
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                  heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                c1 ∧
                  i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                    ib1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                      gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                        heap_length (gc_shared.recordtype.gc_state.seldef.h2 s) +
                                gc_shared.recordtype.gc_state.seldef.n s +
                              heap_length (gc_shared.recordtype.gc_state.seldef.r4 s) =
                            heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                                gc_shared.recordtype.gc_state.seldef.n s1 +
                              heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                          pa1 =
                              word_add p
                                (word_mul bytes_in_word
                                  (n2w
                                    (heap_length
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                        (gc_shared.recordtype.gc_state.seldef.h2 s1))))) ∧
                            pb1 =
                                word_add p
                                  (word_mul bytes_in_word
                                    (n2w
                                      (heap_length
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s1)) +
                                        gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                              p1 =
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length
                                            (APPEND
                                              (APPEND
                                                (APPEND
                                                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                                    (gc_shared.recordtype.gc_state.seldef.h2 s))
                                                  (gc_shared.recordtype.gc_state.seldef.r4 s))
                                                (gc_shared.recordtype.gc_state.seldef.r3 s))
                                              (gc_shared.recordtype.gc_state.seldef.r2 s)) +
                                          LENGTH xs))) ∧
                                len_inv s1 ∧
                                  EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                    (APPEND
                                      (APPEND
                                        (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                          (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                        (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                      (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1.
    gc_move_data gen_conf s = s1 ∧ s1.ok ∧ heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧ conf.len_size + 6 < dimindex (:α) ∧
    arch_width_bits conf.arch_width = dimindex (:α) ∧
    word_gen_gc_move_data conf k
      (p + bytes_in_word * n2w (heap_length s.h1),n2w s.a,p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2)),
       n2w (s.a + s.n),p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2) + s.n),curr,m,dm) = (i1,pa1,ib1,pb1,m1,c1) ∧
    heap_length s.h2 + s.n + heap_length s.r4 ≤ k ∧ len_inv s ∧
    (word_heap curr s.heap conf * word_heap_parts conf p s xs * frame) (fun2set (m,dm)) ∧
    EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap_parts conf p s1 xs1 * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧
      heap_length s1.heap = heap_length s.heap ∧ c1 ∧ i1 = n2w s1.a ∧ ib1 = n2w (s1.a + s1.n) ∧ s1.n = LENGTH xs1 ∧
      len_inv s1 ∧ heap_length (s1.h1 ++ s1.h2 ++ s1.r4) + s1.n = heap_length (s.h1 ++ s.h2 ++ s.r4) + s.n ∧
      pa1 = p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2)) ∧
      pb1 = p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2) + s1.n) ∧
      EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_move_data_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (p : word α) (k : Nat) (s : gc_state (word_loc α) (tag × List (word_loc α))) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (xs : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) :
    gen_gc.gc_move_data gen_conf s = s1 ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
              data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                      word_gen_gc_move_data conf k
                            (word_add p
                                (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s)))),
                              n2w (gc_shared.recordtype.gc_state.seldef.a s),
                              word_add p
                                (word_mul bytes_in_word
                                  (n2w
                                    (heap_length
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                        (gc_shared.recordtype.gc_state.seldef.h2 s))))),
                              n2w (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                              word_add p
                                (word_mul bytes_in_word
                                  (n2w
                                    (heap_length
                                        (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                          (gc_shared.recordtype.gc_state.seldef.h2 s)) +
                                      gc_shared.recordtype.gc_state.seldef.n s))),
                              curr, m, dm) =
                          (i1, pa1, ib1, pb1, m1, c1) ∧
                        heap_length (gc_shared.recordtype.gc_state.seldef.h2 s) +
                                gc_shared.recordtype.gc_state.seldef.n s +
                              heap_length (gc_shared.recordtype.gc_state.seldef.r4 s) ≤
                            k ∧
                          len_inv s ∧
                            STAR
                                (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf)
                                  (word_heap_parts conf p s xs))
                                frame (fun2set (m, dm)) ∧
                              EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                  (APPEND
                                    (APPEND
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                        (gc_shared.recordtype.gc_state.seldef.r3 s))
                                      (gc_shared.recordtype.gc_state.seldef.r2 s))
                                    (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                                LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧ good_dimindex α →
      ∃ xs1,
        STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf) (word_heap_parts conf p s1 xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              c1 ∧
                i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                  ib1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                    gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                      len_inv s1 ∧
                        heap_length
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                    (gc_shared.recordtype.gc_state.seldef.h2 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r4 s1)) +
                              gc_shared.recordtype.gc_state.seldef.n s1 =
                            heap_length
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                    (gc_shared.recordtype.gc_state.seldef.h2 s))
                                  (gc_shared.recordtype.gc_state.seldef.r4 s)) +
                              gc_shared.recordtype.gc_state.seldef.n s ∧
                          pa1 =
                              word_add p
                                (word_mul bytes_in_word
                                  (n2w
                                    (heap_length
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                        (gc_shared.recordtype.gc_state.seldef.h2 s1))))) ∧
                            pb1 =
                                word_add p
                                  (word_mul bytes_in_word
                                    (n2w
                                      (heap_length
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s1)) +
                                        gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                              EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                (APPEND
                                  (APPEND
                                    (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                      (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                    (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀t. LENGTH t ≤ SUM (MAP el_length t) -/
theorem LENGTH_LESS_EQ_SUM_el_length {α β : Type} [Nonempty α] [Nonempty β] (t : List (heap_element α β)) :
    LENGTH t ≤ SUM (MAP el_length t) := by
  hol4 ⟨t⟩ (Induct
  \\ fs []
  \\ Cases
  \\ fs [el_length_def])

/- HOL4: ∀k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1.
    gc_move_loop gen_conf s k = s1 ∧ s1.ok ∧ heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧ s.r3 = [] ∧
    s.r2 = [] ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧ conf.len_size + 6 < dimindex (:α) ∧
    arch_width_bits conf.arch_width = dimindex (:α) ∧
    word_gen_gc_move_loop conf k
      (p + bytes_in_word * n2w (heap_length s.h1),n2w s.a,p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2)),
       n2w (s.a + s.n),p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2) + s.n),
       p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2 ++ s.r4) + s.n),curr,m,dm) = (i1,pa1,ib1,pb1,m1,c1) ∧
    len_inv s ∧ (word_heap curr s.heap conf * word_heap_parts conf p s xs * frame) (fun2set (m,dm)) ∧
    EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap_parts conf p s1 xs1 * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧
      s1.r4 = [] ∧ s1.r3 = [] ∧ s1.r2 = [] ∧ heap_length s1.heap = heap_length s.heap ∧ c1 ∧ i1 = n2w s1.a ∧
      s1.n = LENGTH xs1 ∧ len_inv s1 ∧ pa1 = p + bytes_in_word * n2w (heap_length s1.h1) ∧
      pb1 = p + bytes_in_word * n2w (heap_length s1.h1 + s1.n) ∧ ib1 = n2w (s1.a + s1.n) ∧
      EVERY (is_Ref gen_conf.isRef) s1.r1 -/
theorem word_gen_gc_move_loop_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (p : word α) (k : Nat) (s : gc_state (word_loc α) (tag × List (word_loc α))) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (xs : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) :
    gen_gc.gc_move_loop gen_conf s k = s1 ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
              data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                gc_shared.recordtype.gc_state.seldef.r3 s = [] ∧
                  gc_shared.recordtype.gc_state.seldef.r2 s = [] ∧
                    (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                      data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                          word_gen_gc_move_loop conf k
                                (word_add p
                                    (word_mul bytes_in_word
                                      (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s)))),
                                  n2w (gc_shared.recordtype.gc_state.seldef.a s),
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s))))),
                                  n2w
                                    (gc_shared.recordtype.gc_state.seldef.a s + gc_shared.recordtype.gc_state.seldef.n s),
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length
                                            (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                              (gc_shared.recordtype.gc_state.seldef.h2 s)) +
                                          gc_shared.recordtype.gc_state.seldef.n s))),
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length
                                            (APPEND
                                              (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                                (gc_shared.recordtype.gc_state.seldef.h2 s))
                                              (gc_shared.recordtype.gc_state.seldef.r4 s)) +
                                          gc_shared.recordtype.gc_state.seldef.n s))),
                                  curr, m, dm) =
                              (i1, pa1, ib1, pb1, m1, c1) ∧
                            len_inv s ∧
                              STAR
                                  (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s) conf)
                                    (word_heap_parts conf p s xs))
                                  frame (fun2set (m, dm)) ∧
                                EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                    (APPEND
                                      (APPEND
                                        (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                          (gc_shared.recordtype.gc_state.seldef.r3 s))
                                        (gc_shared.recordtype.gc_state.seldef.r2 s))
                                      (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                                  LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧ good_dimindex α →
      ∃ xs1,
        STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf) (word_heap_parts conf p s1 xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s1 = [] ∧
              gc_shared.recordtype.gc_state.seldef.r3 s1 = [] ∧
                gc_shared.recordtype.gc_state.seldef.r2 s1 = [] ∧
                  heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                      heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                    c1 ∧
                      i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                        gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                          len_inv s1 ∧
                            pa1 =
                                word_add p
                                  (word_mul bytes_in_word
                                    (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1)))) ∧
                              pb1 =
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1) +
                                          gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                                ib1 =
                                    n2w
                                      (gc_shared.recordtype.gc_state.seldef.a s1 +
                                        gc_shared.recordtype.gc_state.seldef.n s1) ∧
                                  EVERY (is_Ref (gen_gc_conf.isRef gen_conf)) (gc_shared.recordtype.gc_state.seldef.r1 s1) := by
  replayed

/- HOL4: ∀m dm curr s1 pb1 pa1 m1 ib1 i1 frame c1 roots heap roots1 roots1' new.
    gen_gc gen_conf (roots,heap) = (roots1,s1) ∧ s1.ok ∧
    word_gen_gc conf (MAP (word_addr conf) roots,curr,new,bytes_in_word * n2w (heap_length heap),m,dm) =
    (roots1',i1,pa1,ib1,pb1,m1,c1) ∧ heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧ conf.len_size + 6 < dimindex (:α) ∧
    arch_width_bits conf.arch_width = dimindex (:α) ∧ good_dimindex (:α) ∧
    (word_heap curr heap conf * word_list_exists new (heap_length heap) * frame) (fun2set (m,dm)) ∧ good_dimindex (:α) ⇒
    ∃xs1.
      (word_heap curr s1.heap conf * word_heap_parts conf new s1 xs1 * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧
      s1.r4 = [] ∧ s1.r3 = [] ∧ s1.r2 = [] ∧ roots1' = MAP (word_addr conf) roots1 ∧
      heap_length s1.heap = heap_length heap ∧ c1 ∧ i1 = n2w s1.a ∧ ib1 = n2w (s1.a + s1.n) ∧
      pa1 = new + bytes_in_word * n2w (heap_length s1.h1) ∧ pb1 = new + bytes_in_word * n2w (heap_length s1.h1 + s1.n) ∧
      roots1' = MAP (word_addr conf) roots1 ∧ s1.n = LENGTH xs1 ∧ len_inv s1 ∧ EVERY (is_Ref gen_conf.isRef) s1.r1 -/
theorem word_gen_gc_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_conf (tag × List (word_loc α))) (conf : config) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pb1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (ib1 : word α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots1 : List (heap_address (word_loc α))) (roots1' : List (word_loc α)) (new : word α) :
    gen_gc gen_conf (roots, heap) = (roots1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          word_gen_gc conf
                (MAP (word_addr conf) roots, curr, new, word_mul bytes_in_word (n2w (heap_length heap)), m, dm) =
              (roots1', i1, pa1, ib1, pb1, m1, c1) ∧
            heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
              heap_length heap * (dimindex α / 8) < dimword α ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  (∀ (t : tag) (r : List (word_loc α)), gen_gc_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                    data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                      arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                        good_dimindex α ∧
                          STAR (STAR (word_heap curr heap conf) (word_list_exists new (heap_length heap))) frame
                              (fun2set (m, dm)) ∧
                            good_dimindex α →
      ∃ xs1,
        STAR (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.heap s1) conf) (word_heap_parts conf new s1 xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s1 = [] ∧
              gc_shared.recordtype.gc_state.seldef.r3 s1 = [] ∧
                gc_shared.recordtype.gc_state.seldef.r2 s1 = [] ∧
                  roots1' = MAP (word_addr conf) roots1 ∧
                    heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) = heap_length heap ∧
                      c1 ∧
                        i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                          ib1 =
                              n2w
                                (gc_shared.recordtype.gc_state.seldef.a s1 + gc_shared.recordtype.gc_state.seldef.n s1) ∧
                            pa1 =
                                word_add new
                                  (word_mul bytes_in_word
                                    (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1)))) ∧
                              pb1 =
                                  word_add new
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1) +
                                          gc_shared.recordtype.gc_state.seldef.n s1))) ∧
                                roots1' = MAP (word_addr conf) roots1 ∧
                                  gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                                    len_inv s1 ∧
                                      EVERY (is_Ref (gen_gc_conf.isRef gen_conf))
                                        (gc_shared.recordtype.gc_state.seldef.r1 s1) := by
  replayed

/- HOL4: ∀h1 n h2 a b ok.
    gc_forward_ptr n (h1 ++ h2) a b ok =
    if n < heap_length h1 then (λ(h,ok). (h ++ h2,ok)) (gc_forward_ptr n h1 a b ok)
    else (λ(h,ok). (h1 ++ h,ok)) (gc_forward_ptr (n − heap_length h1) h2 a b ok) -/
theorem gc_forward_ptr_APPEND {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (n : Nat) (h2 : List (heap_element α β)) (a : Nat) (b : α) (ok : Prop) :
    gc_forward_ptr n (APPEND h1 h2) a b ok =
      if n < heap_length h1 then
        let (h, ok) := gc_forward_ptr n h1 a b ok;
        (APPEND h h2, ok)
      else
        let (h, ok) := gc_forward_ptr (n - heap_length h1) h2 a b ok;
        (APPEND h1 h, ok) := by
  hol4 ⟨h1 n h2 a b ok⟩ (Induct
  >- fs [pair.ELIM_UNCURRY]
  \\ Cases
  \\ rpt strip_tac
  \\ fs [gc_forward_ptr_def]
  \\ fs [el_length_def, heap_length_def]
  \\ rw_ []
  \\ fs []
  \\ fs [pair.ELIM_UNCURRY])

/- HOL4: heap_split (heap_length h1) (h1 ++ h2) = SOME (h1,h2) -/
theorem heap_split_APPEND {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split (heap_length h1) (APPEND h1 h2) = some (h1, h2) := by
  hol4 ⟨⟩ (Induct_on h1
  \\ fs [heap_split_def, heap_length_def])

/- HOL4: heap_split (SUM (MAP el_length h1)) (h1 ++ h2) = SOME (h1,h2) -/
theorem heap_split_APPEND' {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split (SUM (MAP el_length h1)) (APPEND h1 h2) = some (h1, h2) := by
  replayed

/- HOL4: heap_drop (heap_length h1) (h1 ++ h2) = h2 -/
theorem heap_drop_APPEND {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_drop (heap_length h1) (APPEND h1 h2) = h2 := by
  hol4 ⟨⟩ (rw_ [heap_drop_def, heap_split_APPEND])

/- HOL4: heap_take (heap_length h1) (h1 ++ h2) = h1 -/
theorem heap_take_APPEND {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_take (heap_length h1) (APPEND h1 h2) = h1 := by
  hol4 ⟨⟩ (rw_ [heap_take_def, heap_split_APPEND])

/- HOL4: heap_drop 0 h = h -/
theorem heap_drop_0 {α β : Type} [Nonempty α] [Nonempty β] (h : List (heap_element α β)) : heap_drop 0 h = h := by
  hol4 ⟨⟩ (Cases_on h
  \\ fs [heap_drop_def, heap_split_def])

/- HOL4: ∀h1 h2 n h3 l n' b ok ok1 heap a b'.
    heap_lookup n (h1 ++ h2 ++ h3) = SOME (DataElement l n' b) ∧
    gc_forward_ptr n (h1 ++ h2 ++ h3) a b' ok = (heap,ok1) ∧ n ≥ heap_length h1 ∧ n < heap_length (h1 ++ h2) ⇒
    heap = h1 ++ heap_take (heap_length h2) (heap_drop (heap_length h1) heap) ++ h3 -/
theorem gc_forward_ptr_heap_split {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (n : Nat) (h3 : List (heap_element α β)) (l : List (heap_address α)) (n' : Nat) (b : β) (ok : Prop) (ok1 : Prop) (heap : List (heap_element α β)) (a : Nat) (b' : α) :
    heap_lookup n (APPEND (APPEND h1 h2) h3) = some (heap_element.DataElement l n' b) ∧
        gc_forward_ptr n (APPEND (APPEND h1 h2) h3) a b' ok = (heap, ok1) ∧
          n ≥ heap_length h1 ∧ n < heap_length (APPEND h1 h2) →
      heap = APPEND (APPEND h1 (heap_take (heap_length h2) (heap_drop (heap_length h1) heap))) h3 := by
  replayed

/- HOL4: gc_move conf s x = (x1,s1) ∧ heap_segment (conf.gen_start,conf.refs_start) s.heap = SOME (h1,h2,h3) ∧
  conf.gen_start ≤ conf.refs_start ⇒
  s1.heap = h1 ++ heap_take (heap_length h2) (heap_drop (heap_length h1) s1.heap) ++ h3 -/
theorem partial_gc_move_heap_split {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (s : gc_state α β) (x : heap_address α) (x1 : heap_address α) (s1 : gc_state α β) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (h3 : List (heap_element α β)) :
    gen_gc_partial.gc_move conf s x = (x1, s1) ∧
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf)
              (gc_shared.recordtype.gc_state.seldef.heap s) =
            some (h1, h2, h3) ∧
          gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf →
      gc_shared.recordtype.gc_state.seldef.heap s1 =
        APPEND
          (APPEND h1
            (heap_take (heap_length h2) (heap_drop (heap_length h1) (gc_shared.recordtype.gc_state.seldef.heap s1))))
          h3 := by
  replayed

/- HOL4: ∀x conf s x1 s1 h1 h2 h3.
    gc_move_list conf s x = (x1,s1) ∧ heap_segment (conf.gen_start,conf.refs_start) s.heap = SOME (h1,h2,h3) ∧
    conf.gen_start ≤ conf.refs_start ⇒
    s1.heap = h1 ++ heap_take (heap_length h2) (heap_drop (heap_length h1) s1.heap) ++ h3 -/
theorem partial_gc_move_list_heap_split {α β : Type} [Nonempty α] [Nonempty β] (x : List (heap_address α)) (conf : gen_gc_partial_conf β) (s : gc_state α β) (x1 : List (heap_address α)) (s1 : gc_state α β) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (h3 : List (heap_element α β)) :
    gen_gc_partial.gc_move_list conf s x = (x1, s1) ∧
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf)
              (gc_shared.recordtype.gc_state.seldef.heap s) =
            some (h1, h2, h3) ∧
          gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf →
      gc_shared.recordtype.gc_state.seldef.heap s1 =
        APPEND
          (APPEND h1
            (heap_take (heap_length h2) (heap_drop (heap_length h1) (gc_shared.recordtype.gc_state.seldef.heap s1))))
          h3 := by
  replayed

/- HOL4: gc_move gc_conf gcstate x = (x1,gcstate1) ∧ gcstate.h2 = [] ∧ gcstate.r4 = [] ∧ gcstate1.ok ∧
  gc_conf.limit = heap_length gcstate.heap ∧ good_dimindex (:α) ∧ conf.len_size + 6 < dimindex (:α) ∧
  arch_width_bits conf.arch_width = dimindex (:α) ∧ heap_length gcstate.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
  gc_conf.gen_start ≤ gc_conf.refs_start ∧ gc_conf.refs_start ≤ heap_length gcstate.heap ∧
  heap_segment (gc_conf.gen_start,gc_conf.refs_start) gcstate.heap = SOME (old,current,refs) ∧
  heap_length gcstate.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
  (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
  (∀t r. gc_conf.isRef (t,r) ⇔ isMutTag t) ∧
  word_gen_gc_partial_move conf
    (word_addr conf x,n2w gcstate.a,pa,curr,m,dm,bytes_in_word * n2w gc_conf.gen_start,
     bytes_in_word * n2w gc_conf.refs_start) = (w,i1,pa1,m1,c1) ∧ LENGTH xs = gcstate.n ⇒
  ∃xs1 current1.
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1 conf * word_heap pa gcstate1.h2 conf *
     word_list pa1 xs1 * frame) (fun2set (m1,dm)) ∧ w = word_addr conf x1 ∧
    heap_length gcstate1.heap = heap_length gcstate.heap ∧
    heap_segment (gc_conf.gen_start,gc_conf.refs_start) gcstate1.heap = SOME (old,current1,refs) ∧ c1 ∧
    i1 = n2w gcstate1.a ∧ gcstate1.n = LENGTH xs1 ∧
    gcstate.n = heap_length gcstate1.h2 + gcstate1.n + heap_length gcstate1.r4 ∧
    pa1 = pa + bytes_in_word * n2w (heap_length gcstate1.h2) -/
theorem word_gen_gc_partial_move_thm {α : Type} [Nonempty α] (gc_conf : gen_gc_partial_conf (tag × List (word_loc α))) (gcstate : gc_state (word_loc α) (tag × List (word_loc α))) (x : heap_address (word_loc α)) (x1 : heap_address (word_loc α)) (gcstate1 : gc_state (word_loc α) (tag × List (word_loc α))) (conf : config) (old : List (heap_element (word_loc α) (tag × List (word_loc α)))) (current : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (curr : word α) (pa : word α) (xs : List (word_loc α)) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) (w : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    gen_gc_partial.gc_move gc_conf gcstate x = (x1, gcstate1) ∧
        gc_shared.recordtype.gc_state.seldef.h2 gcstate = [] ∧
          gc_shared.recordtype.gc_state.seldef.r4 gcstate = [] ∧
            gc_shared.recordtype.gc_state.seldef.ok gcstate1 ∧
              gen_gc_partial_conf.limit gc_conf = heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate) ∧
                good_dimindex α ∧
                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α ∧
                      heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate) ≤
                          dimword α / 2 ^ shift_length conf ∧
                        gen_gc_partial_conf.gen_start gc_conf ≤ gen_gc_partial_conf.refs_start gc_conf ∧
                          gen_gc_partial_conf.refs_start gc_conf ≤
                              heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate) ∧
                            heap_segment (gen_gc_partial_conf.gen_start gc_conf, gen_gc_partial_conf.refs_start gc_conf)
                                  (gc_shared.recordtype.gc_state.seldef.heap gcstate) =
                                some (old, current, refs) ∧
                              heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate) * (dimindex α / 8) <
                                  dimword α ∧
                                STAR
                                    (STAR
                                      (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current
                                        conf)
                                      (word_list pa xs))
                                    frame (fun2set (m, dm)) ∧
                                  (∀ (t : tag) (r : List (word_loc α)),
                                      gen_gc_partial_conf.isRef gc_conf (t, r) = isMutTag t) ∧
                                    word_gen_gc_partial_move conf
                                          (word_addr conf x, n2w (gc_shared.recordtype.gc_state.seldef.a gcstate), pa,
                                            curr, m, dm,
                                            word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gc_conf)),
                                            word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gc_conf))) =
                                        (w, i1, pa1, m1, c1) ∧
                                      LENGTH xs = gc_shared.recordtype.gc_state.seldef.n gcstate →
      ∃ xs1 current1,
        STAR
            (STAR
              (STAR (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current1 conf)
                (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 gcstate1) conf))
              (word_list pa1 xs1))
            frame (fun2set (m1, dm)) ∧
          w = word_addr conf x1 ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap gcstate) ∧
              heap_segment (gen_gc_partial_conf.gen_start gc_conf, gen_gc_partial_conf.refs_start gc_conf)
                    (gc_shared.recordtype.gc_state.seldef.heap gcstate1) =
                  some (old, current1, refs) ∧
                c1 ∧
                  i1 = n2w (gc_shared.recordtype.gc_state.seldef.a gcstate1) ∧
                    gc_shared.recordtype.gc_state.seldef.n gcstate1 = LENGTH xs1 ∧
                      gc_shared.recordtype.gc_state.seldef.n gcstate =
                          heap_length (gc_shared.recordtype.gc_state.seldef.h2 gcstate1) +
                              gc_shared.recordtype.gc_state.seldef.n gcstate1 +
                            heap_length (gc_shared.recordtype.gc_state.seldef.r4 gcstate1) ∧
                        pa1 =
                          word_add pa
                            (word_mul bytes_in_word
                              (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 gcstate1)))) := by
  replayed

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move gen_conf s x = (y1,t1) ∧ gc_move gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒
    y1 = y2 ∧ ∃x1 x2. t2 = t1 with <|h2 := x1; r4 := x2|> -/
theorem gc_partial_move_ok_irr {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : heap_address α) (s : gc_state α β) (y1 : heap_address α) (y2 : heap_address α) (t1 : gc_state α β) (t2 : gc_state α β) (h2 : List (heap_element α β)) (r4 : List (heap_element α β)) :
    gen_gc_partial.gc_move gen_conf s x = (y1, t1) ∧
        gen_gc_partial.gc_move gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
            x =
          (y2, t2) →
      y1 = y2 ∧
        ∃ x1 x2,
          t2 =
            gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1) := by
  replayed

/- HOL4: gc_move gen_conf s x = (x1,s1) ∧ s1.ok ⇒ s.ok -/
theorem gc_partial_move_ok_before {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (s : gc_state α β) (x : heap_address α) (x1 : heap_address α) (s1 : gc_state α β) :
    gen_gc_partial.gc_move gen_conf s x = (x1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.ok s := by
  replayed

/- HOL4: ∀x s x1 s1. gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ⇒ s.ok -/
theorem gc_partial_move_list_ok_before {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : List (heap_address α)) (s : gc_state α β) (x1 : List (heap_address α)) (s1 : gc_state α β) :
    gen_gc_partial.gc_move_list gen_conf s x = (x1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.ok s := by
  hol4 ⟨x s x1 s1⟩ (Induct_on x
  \\ fs [gc_move_list_def]
  \\ rpt strip_tac
  \\ ((pairarg_tac
   \\ fs []) \\ (pairarg_tac
   \\ fs []))
  \\ metis_tac [gc_partial_move_ok_before])

/- HOL4: ∀x s x1 s1. gc_move_ref_list gen_conf s x = (x1,s1) ∧ s1.ok ⇒ s.ok -/
theorem gc_partial_move_ref_list_ok_before {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (gen_conf : gen_gc_partial_conf γ) (x : List (heap_element α β)) (s : gc_state α γ) (x1 : List (heap_element α β)) (s1 : gc_state α γ) :
    gc_move_ref_list gen_conf s x = (x1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.ok s := by
  hol4 ⟨x s x1 s1⟩ (Induct
  \\ Cases
  \\ fs [gc_move_ref_list_def]
  \\ rpt strip_tac
  \\ ((pairarg_tac
   \\ fs []) \\ (pairarg_tac
   \\ fs []))
  \\ metis_tac [gc_partial_move_list_ok_before])

/- HOL4: ∀gen_conf s s1. gc_move_data gen_conf s = s1 ∧ s1.ok ⇒ s.ok -/
theorem gc_partial_move_data_ok_before {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf α) (s : gc_state β α) (s1 : gc_state β α) :
    gen_gc_partial.gc_move_data gen_conf s = s1 ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.ok s := by
  hol4 ⟨gen_conf s s1⟩ (recInduct gc_move_data_ind
  \\ rw_ []
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_data_def]
  \\ rpt (CASE_TAC
   \\ simp_ [])
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ imp_res_tac gc_partial_move_list_ok_before)

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move_list gen_conf s x = (y1,t1) ∧ t1.ok ∧ gc_move_list gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒
    t2.ok -/
theorem gc_partial_move_list_ok_irr {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : List (heap_address α)) (s : gc_state α β) (y1 : List (heap_address α)) (y2 : List (heap_address α)) (t1 : gc_state α β) (t2 : gc_state α β) (h2 : List (heap_element α β)) (r4 : List (heap_element α β)) :
    gen_gc_partial.gc_move_list gen_conf s x = (y1, t1) ∧
        gc_shared.recordtype.gc_state.seldef.ok t1 ∧
          gen_gc_partial.gc_move_list gen_conf
              (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2)
                (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
              x =
            (y2, t2) →
      gc_shared.recordtype.gc_state.seldef.ok t2 := by
  replayed

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move_list gen_conf s x = (y1,t1) ∧ gc_move_list gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒
    y1 = y2 ∧ ∃x1 x2. t2 = t1 with <|h2 := x1; r4 := x2|> -/
theorem gc_partial_move_list_ok_irr' {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : List (heap_address α)) (s : gc_state α β) (y1 : List (heap_address α)) (y2 : List (heap_address α)) (t1 : gc_state α β) (t2 : gc_state α β) (h2 : List (heap_element α β)) (r4 : List (heap_element α β)) :
    gen_gc_partial.gc_move_list gen_conf s x = (y1, t1) ∧
        gen_gc_partial.gc_move_list gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
            x =
          (y2, t2) →
      y1 = y2 ∧
        ∃ x1 x2,
          t2 =
            gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1) := by
  replayed

/- HOL4: ∀x s y1 y2 t1 t2 h2 r4.
    gc_move_ref_list gen_conf s x = (y1,t1) ∧ t1.ok ∧
    gc_move_ref_list gen_conf (s with <|h2 := h2; r4 := r4|>) x = (y2,t2) ⇒
    t2.ok -/
theorem gc_partial_move_ref_list_ok_irr {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (gen_conf : gen_gc_partial_conf γ) (x : List (heap_element α β)) (s : gc_state α γ) (y1 : List (heap_element α β)) (y2 : List (heap_element α β)) (t1 : gc_state α γ) (t2 : gc_state α γ) (h2 : List (heap_element α γ)) (r4 : List (heap_element α γ)) :
    gc_move_ref_list gen_conf s x = (y1, t1) ∧
        gc_shared.recordtype.gc_state.seldef.ok t1 ∧
          gc_move_ref_list gen_conf
              (gc_shared.recordtype.gc_state.seldef.h2_fupd (K h2)
                (gc_shared.recordtype.gc_state.seldef.r4_fupd (K r4) s))
              x =
            (y2, t2) →
      gc_shared.recordtype.gc_state.seldef.ok t2 := by
  replayed

/- HOL4: ∀x s y t.
    gc_move gen_conf s x = (y,t) ∧ t.ok ⇒
    (let
       (y,s1) = gc_move gen_conf (s with <|h2 := []; r4 := []|>) x
     in
       (y,s1 with <|h2 := s.h2 ++ s1.h2; r4 := s1.r4 ++ s.r4|>)) = (y,t) -/
theorem gc_partial_move_with_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : heap_address α) (s : gc_state α β) (y : heap_address α) (t : gc_state α β) :
    gen_gc_partial.gc_move gen_conf s x = (y, t) ∧ gc_shared.recordtype.gc_state.seldef.ok t →
      (let (y, s1) :=
          gen_gc_partial.gc_move gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K []) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
            x;
        (y,
          gc_shared.recordtype.gc_state.seldef.h2_fupd
            (K (APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) (gc_shared.recordtype.gc_state.seldef.h2 s1)))
            (gc_shared.recordtype.gc_state.seldef.r4_fupd
              (K (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1) (gc_shared.recordtype.gc_state.seldef.r4 s)))
              s1))) =
        (y, t) := by
  replayed

/- HOL4: ∀x s y t h2 r4 y1 t1.
    gc_move gen_conf s x = (y1,t1) ∧ t1.ok ⇒
    ∃x1 x2.
      t1.h2 = s.h2 ++ x1 ∧ t1.r4 = x2 ++ s.r4 ∧
      gc_move gen_conf (s with <|h2 := []; r4 := []|>) x = (y1,t1 with <|h2 := x1; r4 := x2|>) -/
theorem gc_partial_move_with_NIL_LEMMA {α β γ δ ε φ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] (gen_conf : gen_gc_partial_conf β) (x : heap_address α) (s : gc_state α β) (y : γ) (t : δ) (h2 : ε) (r4 : φ) (y1 : heap_address α) (t1 : gc_state α β) :
    gen_gc_partial.gc_move gen_conf s x = (y1, t1) ∧ gc_shared.recordtype.gc_state.seldef.ok t1 →
      ∃ x1 x2,
        gc_shared.recordtype.gc_state.seldef.h2 t1 = APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) x1 ∧
          gc_shared.recordtype.gc_state.seldef.r4 t1 = APPEND x2 (gc_shared.recordtype.gc_state.seldef.r4 s) ∧
            gen_gc_partial.gc_move gen_conf
                (gc_shared.recordtype.gc_state.seldef.h2_fupd (K [])
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
                x =
              (y1,
                gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1)
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1)) := by
  hol4 ⟨x s y t h2 r4 y1 t1⟩ (Cases
  \\ fs [gen_gc_partial.gc_move_def]
  \\ rw_ []
  \\ fs [gc_shared.gc_state_component_equality]
  \\ CASE_TAC
  \\ fs [gc_shared.gc_state_component_equality]
  \\ CASE_TAC
  \\ fs [gc_shared.gc_state_component_equality]
  \\ rpt (pairarg_tac
   \\ fs [])
  \\ rveq
  \\ fs [])

/- HOL4: ∀x s y1 t1.
    gc_move_list gen_conf s x = (y1,t1) ∧ t1.ok ⇒
    ∃x1 x2.
      t1.h2 = s.h2 ++ x1 ∧ t1.r4 = x2 ++ s.r4 ∧
      gc_move_list gen_conf (s with <|h2 := []; r4 := []|>) x = (y1,t1 with <|h2 := x1; r4 := x2|>) -/
theorem gc_partial_move_list_with_NIL_LEMMA {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : List (heap_address α)) (s : gc_state α β) (y1 : List (heap_address α)) (t1 : gc_state α β) :
    gen_gc_partial.gc_move_list gen_conf s x = (y1, t1) ∧ gc_shared.recordtype.gc_state.seldef.ok t1 →
      ∃ x1 x2,
        gc_shared.recordtype.gc_state.seldef.h2 t1 = APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) x1 ∧
          gc_shared.recordtype.gc_state.seldef.r4 t1 = APPEND x2 (gc_shared.recordtype.gc_state.seldef.r4 s) ∧
            gen_gc_partial.gc_move_list gen_conf
                (gc_shared.recordtype.gc_state.seldef.h2_fupd (K [])
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
                x =
              (y1,
                gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1)
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1)) := by
  replayed

/- HOL4: ∀x s y t.
    gc_move_list gen_conf s x = (y,t) ∧ t.ok ⇒
    (let
       (y,s1) = gc_move_list gen_conf (s with <|h2 := []; r4 := []|>) x
     in
       (y,s1 with <|h2 := s.h2 ++ s1.h2; r4 := s1.r4 ++ s.r4|>)) = (y,t) -/
theorem gc_partial_move_list_with_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (x : List (heap_address α)) (s : gc_state α β) (y : List (heap_address α)) (t : gc_state α β) :
    gen_gc_partial.gc_move_list gen_conf s x = (y, t) ∧ gc_shared.recordtype.gc_state.seldef.ok t →
      (let (y, s1) :=
          gen_gc_partial.gc_move_list gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K []) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
            x;
        (y,
          gc_shared.recordtype.gc_state.seldef.h2_fupd
            (K (APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) (gc_shared.recordtype.gc_state.seldef.h2 s1)))
            (gc_shared.recordtype.gc_state.seldef.r4_fupd
              (K (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1) (gc_shared.recordtype.gc_state.seldef.r4 s)))
              s1))) =
        (y, t) := by
  hol4 ⟨x s y t⟩ (rw_ []
  \\ drule gc_partial_move_list_with_NIL_LEMMA
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality])

/- HOL4: ∀x s y1 t1.
    gc_move_ref_list gen_conf s x = (y1,t1) ∧ t1.ok ⇒
    ∃x1 x2.
      t1.h2 = s.h2 ++ x1 ∧ t1.r4 = x2 ++ s.r4 ∧
      gc_move_ref_list gen_conf (s with <|h2 := []; r4 := []|>) x = (y1,t1 with <|h2 := x1; r4 := x2|>) -/
theorem gc_partial_move_ref_list_with_NIL_LEMMA {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (gen_conf : gen_gc_partial_conf γ) (x : List (heap_element α β)) (s : gc_state α γ) (y1 : List (heap_element α β)) (t1 : gc_state α γ) :
    gc_move_ref_list gen_conf s x = (y1, t1) ∧ gc_shared.recordtype.gc_state.seldef.ok t1 →
      ∃ x1 x2,
        gc_shared.recordtype.gc_state.seldef.h2 t1 = APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) x1 ∧
          gc_shared.recordtype.gc_state.seldef.r4 t1 = APPEND x2 (gc_shared.recordtype.gc_state.seldef.r4 s) ∧
            gc_move_ref_list gen_conf
                (gc_shared.recordtype.gc_state.seldef.h2_fupd (K [])
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
                x =
              (y1,
                gc_shared.recordtype.gc_state.seldef.h2_fupd (K x1)
                  (gc_shared.recordtype.gc_state.seldef.r4_fupd (K x2) t1)) := by
  replayed

/- HOL4: ∀x s y t.
    gc_move_ref_list gen_conf s x = (y,t) ∧ t.ok ⇒
    (let
       (y,s1) = gc_move_ref_list gen_conf (s with <|h2 := []; r4 := []|>) x
     in
       (y,s1 with <|h2 := s.h2 ++ s1.h2; r4 := s1.r4 ++ s.r4|>)) = (y,t) -/
theorem gc_partial_move_ref_list_with_NIL {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (gen_conf : gen_gc_partial_conf γ) (x : List (heap_element α β)) (s : gc_state α γ) (y : List (heap_element α β)) (t : gc_state α γ) :
    gc_move_ref_list gen_conf s x = (y, t) ∧ gc_shared.recordtype.gc_state.seldef.ok t →
      (let (y, s1) :=
          gc_move_ref_list gen_conf
            (gc_shared.recordtype.gc_state.seldef.h2_fupd (K []) (gc_shared.recordtype.gc_state.seldef.r4_fupd (K []) s))
            x;
        (y,
          gc_shared.recordtype.gc_state.seldef.h2_fupd
            (K (APPEND (gc_shared.recordtype.gc_state.seldef.h2 s) (gc_shared.recordtype.gc_state.seldef.h2 s1)))
            (gc_shared.recordtype.gc_state.seldef.r4_fupd
              (K (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1) (gc_shared.recordtype.gc_state.seldef.r4 s)))
              s1))) =
        (y, t) := by
  hol4 ⟨x s y t⟩ (rw_ []
  \\ drule gc_partial_move_ref_list_with_NIL_LEMMA
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ fs [gc_shared.gc_state_component_equality])

/- HOL4: ∀x xs x1 w s1 s pa1 pa m1 m i1 frame dm curr c1 old current refs.
    gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧ gen_conf.limit = heap_length s.heap ∧
    heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧ gen_conf.gen_start ≤ gen_conf.refs_start ∧
    gen_conf.refs_start ≤ heap_length s.heap ∧
    heap_segment (gen_conf.gen_start,gen_conf.refs_start) s.heap = SOME (old,current,refs) ∧
    (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧ heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf * word_list pa xs * frame) (fun2set (m,dm)) ∧
    word_gen_gc_partial_move_roots conf
      (MAP (word_addr conf) x,n2w s.a,pa,curr,m,dm,bytes_in_word * n2w gen_conf.gen_start,
       bytes_in_word * n2w gen_conf.refs_start) = (w,i1,pa1,m1,c1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1 conf * word_heap pa s1.h2 conf *
       word_list pa1 xs1 * frame) (fun2set (m1,dm)) ∧ w = MAP (word_addr conf) x1 ∧
      heap_length s1.heap = heap_length s.heap ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (old,current1,refs) ∧ c1 ∧ i1 = n2w s1.a ∧
      s1.n = LENGTH xs1 ∧ s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧
      pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) -/
theorem word_gen_gc_partial_move_roots_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (x : List (heap_address (word_loc α))) (xs : List (word_loc α)) (x1 : List (heap_address (word_loc α))) (w : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (pa : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (dm : word α → Prop) (curr : word α) (c1 : Prop) (old : List (heap_element (word_loc α) (tag × List (word_loc α)))) (current : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    gen_gc_partial.gc_move_list gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              gen_gc_partial_conf.limit gen_conf = heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                  gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                    gen_gc_partial_conf.refs_start gen_conf ≤ heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                      heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                            (gc_shared.recordtype.gc_state.seldef.heap s) =
                          some (old, current, refs) ∧
                        (∀ (t : tag) (r : List (word_loc α)), gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
                            STAR
                                (STAR
                                  (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current
                                    conf)
                                  (word_list pa xs))
                                frame (fun2set (m, dm)) ∧
                              word_gen_gc_partial_move_roots conf
                                    (MAP (word_addr conf) x, n2w (gc_shared.recordtype.gc_state.seldef.a s), pa, curr, m,
                                      dm, word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                      word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf))) =
                                  (w, i1, pa1, m1, c1) ∧
                                LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                                  good_dimindex α ∧
                                    data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                      arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) =
                                        dimindex α →
      ∃ xs1 current1,
        STAR
            (STAR
              (STAR (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current1 conf)
                (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
              (word_list pa1 xs1))
            frame (fun2set (m1, dm)) ∧
          w = MAP (word_addr conf) x1 ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                    (gc_shared.recordtype.gc_state.seldef.heap s1) =
                  some (old, current1, refs) ∧
                c1 ∧
                  i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                    gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                      gc_shared.recordtype.gc_state.seldef.n s =
                          heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                              gc_shared.recordtype.gc_state.seldef.n s1 +
                            heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                        pa1 =
                          word_add pa
                            (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) := by
  replayed

/- HOL4: ∀x xs x1 s1 s pa1 pa m1 m i1 frame dm curr c1 k old current refs.
    gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧ gen_conf.limit = heap_length s.heap ∧
    heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧ gen_conf.gen_start ≤ gen_conf.refs_start ∧
    gen_conf.refs_start ≤ heap_length s.heap ∧
    heap_segment (gen_conf.gen_start,gen_conf.refs_start) s.heap = SOME (old,current,refs) ∧
    (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧ heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf * word_list pa xs *
     word_list k (MAP (word_addr conf) x) * frame) (fun2set (m,dm)) ∧
    word_gen_gc_partial_move_list conf
      (k,n2w (LENGTH x),n2w s.a,pa,curr,m,dm,bytes_in_word * n2w gen_conf.gen_start,
       bytes_in_word * n2w gen_conf.refs_start) = (k1,i1,pa1,m1,c1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ∧
    LENGTH x < dimword (:α) ∧ conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1 conf * word_heap pa s1.h2 conf *
       word_list pa1 xs1 * word_list k (MAP (word_addr conf) x1) * frame) (fun2set (m1,dm)) ∧
      heap_length s1.heap = heap_length s.heap ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (old,current1,refs) ∧ c1 ∧ i1 = n2w s1.a ∧
      s1.n = LENGTH xs1 ∧ s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧ k1 = k + n2w (LENGTH x) * bytes_in_word ∧
      pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) -/
theorem word_gen_gc_partial_move_list_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (k1 : word α) (x : List (heap_address (word_loc α))) (xs : List (word_loc α)) (x1 : List (heap_address (word_loc α))) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (pa : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (dm : word α → Prop) (curr : word α) (c1 : Prop) (k : word α) (old : List (heap_element (word_loc α) (tag × List (word_loc α)))) (current : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    gen_gc_partial.gc_move_list gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              gen_gc_partial_conf.limit gen_conf = heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                  gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                    gen_gc_partial_conf.refs_start gen_conf ≤ heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                      heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                            (gc_shared.recordtype.gc_state.seldef.heap s) =
                          some (old, current, refs) ∧
                        (∀ (t : tag) (r : List (word_loc α)), gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
                            STAR
                                (STAR
                                  (STAR
                                    (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current
                                      conf)
                                    (word_list pa xs))
                                  (word_list k (MAP (word_addr conf) x)))
                                frame (fun2set (m, dm)) ∧
                              word_gen_gc_partial_move_list conf
                                    (k, n2w (LENGTH x), n2w (gc_shared.recordtype.gc_state.seldef.a s), pa, curr, m, dm,
                                      word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                      word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf))) =
                                  (k1, i1, pa1, m1, c1) ∧
                                LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                                  good_dimindex α ∧
                                    LENGTH x < dimword α ∧
                                      data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) =
                                          dimindex α →
      ∃ xs1 current1,
        STAR
            (STAR
              (STAR
                (STAR (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current1 conf)
                  (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
                (word_list pa1 xs1))
              (word_list k (MAP (word_addr conf) x1)))
            frame (fun2set (m1, dm)) ∧
          heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
            heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                  (gc_shared.recordtype.gc_state.seldef.heap s1) =
                some (old, current1, refs) ∧
              c1 ∧
                i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                  gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                    gc_shared.recordtype.gc_state.seldef.n s =
                        heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                            gc_shared.recordtype.gc_state.seldef.n s1 +
                          heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                      k1 = word_add k (word_mul (n2w (LENGTH x)) bytes_in_word) ∧
                        pa1 =
                          word_add pa
                            (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) := by
  replayed

/- HOL4: gc_move gen_conf s x = (x1,s1) ∧ s1.ok ⇒ s.n + heap_length s.h2 = s1.n + heap_length s1.h2 -/
theorem gc_partial_move_heap_lengths {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (s : gc_state α β) (x : heap_address α) (x1 : heap_address α) (s1 : gc_state α β) :
    gen_gc_partial.gc_move gen_conf s x = (x1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.n s + heap_length (gc_shared.recordtype.gc_state.seldef.h2 s) =
        gc_shared.recordtype.gc_state.seldef.n s1 + heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) := by
  replayed

/- HOL4: ∀x gen_conf s x1 s1. gc_move_list gen_conf s x = (x1,s1) ∧ s1.ok ⇒ s.n + heap_length s.h2 = s1.n + heap_length s1.h2 -/
theorem gc_partial_move_list_heap_lengths {α β : Type} [Nonempty α] [Nonempty β] (x : List (heap_address α)) (gen_conf : gen_gc_partial_conf β) (s : gc_state α β) (x1 : List (heap_address α)) (s1 : gc_state α β) :
    gen_gc_partial.gc_move_list gen_conf s x = (x1, s1) ∧ gc_shared.recordtype.gc_state.seldef.ok s1 →
      gc_shared.recordtype.gc_state.seldef.n s + heap_length (gc_shared.recordtype.gc_state.seldef.h2 s) =
        gc_shared.recordtype.gc_state.seldef.n s1 + heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) := by
  hol4 ⟨x gen_conf s x1 s1⟩ (Induct_on x
  \\ rw_ [gen_gc_partial.gc_move_list_def]
  \\ ((pairarg_tac
   \\ gvs []) \\ (pairarg_tac
   \\ gvs []))
  \\ drule_all gc_partial_move_list_ok_before
  \\ rw_ []
  \\ drule_all gc_partial_move_heap_lengths
  \\ rw_ []
  \\ res_tac)

/- HOL4: ∀k s m dm curr xs s1 pa1 m1 i1 frame c1 old current refs.
    gc_move_data gen_conf s = s1 ∧ s1.ok ∧ gen_conf.limit = heap_length s.heap ∧
    heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ gen_conf.gen_start ≤ gen_conf.refs_start ∧
    gen_conf.refs_start ≤ heap_length s.heap ∧
    heap_segment (gen_conf.gen_start,gen_conf.refs_start) s.heap = SOME (old,current,refs) ∧
    conf.len_size + 2 < dimindex (:α) ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    word_gen_gc_partial_move_data conf k
      (p + bytes_in_word * n2w (heap_length s.h1),n2w s.a,p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2)),curr,m,
       dm,bytes_in_word * n2w gen_conf.gen_start,bytes_in_word * n2w gen_conf.refs_start) = (i1,pa1,m1,c1) ∧
    heap_length s.h2 + s.n ≤ k ∧ partial_len_inv s ∧
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf * word_heap p (s.h1 ++ s.h2) conf *
     word_list (p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2))) xs * frame) (fun2set (m,dm)) ∧
    EVERY (is_Ref gen_conf.isRef) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1 conf * word_heap p (s1.h1 ++ s1.h2) conf *
       word_list (p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2))) xs1 * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧
      heap_length s1.heap = heap_length s.heap ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (old,current1,refs) ∧ c1 ∧ i1 = n2w s1.a ∧
      s1.n = LENGTH xs1 ∧ partial_len_inv s1 ∧
      heap_length (s1.h1 ++ s1.h2 ++ s1.r4) + s1.n = heap_length (s.h1 ++ s.h2 ++ s.r4) + s.n ∧
      pa1 = p + bytes_in_word * n2w (heap_length (s1.h1 ++ s1.h2)) ∧
      EVERY (is_Ref gen_conf.isRef) (s1.r4 ++ s1.r3 ++ s1.r2 ++ s1.r1) -/
theorem word_gen_gc_partial_move_data_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (p : word α) (k : Nat) (s : gc_state (word_loc α) (tag × List (word_loc α))) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (xs : List (word_loc α)) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (m1 : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) (old : List (heap_element (word_loc α) (tag × List (word_loc α)))) (current : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    gen_gc_partial.gc_move_data gen_conf s = s1 ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gen_gc_partial_conf.limit gen_conf = heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
              heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
                gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                  gen_gc_partial_conf.refs_start gen_conf ≤ heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                    heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                          (gc_shared.recordtype.gc_state.seldef.heap s) =
                        some (old, current, refs) ∧
                      data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                        (∀ (t : tag) (r : List (word_loc α)), gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                          word_gen_gc_partial_move_data conf k
                                (word_add p
                                    (word_mul bytes_in_word
                                      (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s)))),
                                  n2w (gc_shared.recordtype.gc_state.seldef.a s),
                                  word_add p
                                    (word_mul bytes_in_word
                                      (n2w
                                        (heap_length
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s))))),
                                  curr, m, dm, word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                  word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf))) =
                              (i1, pa1, m1, c1) ∧
                            heap_length (gc_shared.recordtype.gc_state.seldef.h2 s) +
                                  gc_shared.recordtype.gc_state.seldef.n s ≤
                                k ∧
                              partial_len_inv s ∧
                                STAR
                                    (STAR
                                      (STAR
                                        (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old))))
                                          current conf)
                                        (word_heap p
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                            (gc_shared.recordtype.gc_state.seldef.h2 s))
                                          conf))
                                      (word_list
                                        (word_add p
                                          (word_mul bytes_in_word
                                            (n2w
                                              (heap_length
                                                (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                                  (gc_shared.recordtype.gc_state.seldef.h2 s))))))
                                        xs))
                                    frame (fun2set (m, dm)) ∧
                                  EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf))
                                      (APPEND
                                        (APPEND
                                          (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s)
                                            (gc_shared.recordtype.gc_state.seldef.r3 s))
                                          (gc_shared.recordtype.gc_state.seldef.r2 s))
                                        (gc_shared.recordtype.gc_state.seldef.r1 s)) ∧
                                    LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                                      good_dimindex α ∧
                                        data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) =
                                            dimindex α →
      ∃ xs1 current1,
        STAR
            (STAR
              (STAR (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current1 conf)
                (word_heap p
                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1) (gc_shared.recordtype.gc_state.seldef.h2 s1))
                  conf))
              (word_list
                (word_add p
                  (word_mul bytes_in_word
                    (n2w
                      (heap_length
                        (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                          (gc_shared.recordtype.gc_state.seldef.h2 s1))))))
                xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                    (gc_shared.recordtype.gc_state.seldef.heap s1) =
                  some (old, current1, refs) ∧
                c1 ∧
                  i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                    gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                      partial_len_inv s1 ∧
                        heap_length
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                    (gc_shared.recordtype.gc_state.seldef.h2 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r4 s1)) +
                              gc_shared.recordtype.gc_state.seldef.n s1 =
                            heap_length
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s)
                                    (gc_shared.recordtype.gc_state.seldef.h2 s))
                                  (gc_shared.recordtype.gc_state.seldef.r4 s)) +
                              gc_shared.recordtype.gc_state.seldef.n s ∧
                          pa1 =
                              word_add p
                                (word_mul bytes_in_word
                                  (n2w
                                    (heap_length
                                      (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s1)
                                        (gc_shared.recordtype.gc_state.seldef.h2 s1))))) ∧
                            EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf))
                              (APPEND
                                (APPEND
                                  (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s1)
                                    (gc_shared.recordtype.gc_state.seldef.r3 s1))
                                  (gc_shared.recordtype.gc_state.seldef.r2 s1))
                                (gc_shared.recordtype.gc_state.seldef.r1 s1)) := by
  replayed

/- HOL4: ∀x ck xs x1 s1 s pa1 pa m1 m i1 frame dm curr c1 k old current refs.
    gc_move_ref_list gen_conf s x = (x1,s1) ∧ s1.ok ∧ s.h2 = [] ∧ s.r4 = [] ∧ heap_length x ≤ ck ∧
    gen_conf.limit = heap_length s.heap ∧ heap_length s.heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    gen_conf.gen_start ≤ gen_conf.refs_start ∧ gen_conf.refs_start ≤ heap_length s.heap ∧
    heap_segment (gen_conf.gen_start,gen_conf.refs_start) s.heap = SOME (old,current,refs) ∧
    heap_length x ≤ heap_length s.heap ∧ EVERY isRef x ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    heap_length s.heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf * word_list pa xs * word_heap k x conf *
     frame) (fun2set (m,dm)) ∧
    word_gen_gc_partial_move_ref_list ck conf
      (k,n2w s.a,pa,curr,m,dm,T,bytes_in_word * n2w gen_conf.gen_start,bytes_in_word * n2w gen_conf.refs_start,
       k + bytes_in_word * n2w (heap_length x)) = (i1,pa1,m1,c1) ∧ LENGTH xs = s.n ∧ good_dimindex (:α) ∧
    LENGTH x < dimword (:α) ∧ conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1 conf * word_heap pa s1.h2 conf *
       word_list pa1 xs1 * word_heap k x1 conf * frame) (fun2set (m1,dm)) ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (old,current1,refs) ∧
      heap_length s1.heap = heap_length s.heap ∧ c1 ∧ i1 = n2w s1.a ∧ s1.n = LENGTH xs1 ∧ EVERY isRef x1 ∧
      s.n = heap_length s1.h2 + s1.n + heap_length s1.r4 ∧ pa1 = pa + bytes_in_word * n2w (heap_length s1.h2) -/
theorem word_gen_gc_partial_move_ref_list_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (x : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ck : Nat) (xs : List (word_loc α)) (x1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (s : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (pa : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (dm : word α → Prop) (curr : word α) (c1 : Prop) (k : word α) (old : List (heap_element (word_loc α) (tag × List (word_loc α)))) (current : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    gc_move_ref_list gen_conf s x = (x1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          gc_shared.recordtype.gc_state.seldef.h2 s = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s = [] ∧
              heap_length x ≤ ck ∧
                gen_gc_partial_conf.limit gen_conf = heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                  heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ≤ dimword α / 2 ^ shift_length conf ∧
                    gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                      gen_gc_partial_conf.refs_start gen_conf ≤
                          heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                        heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                              (gc_shared.recordtype.gc_state.seldef.heap s) =
                            some (old, current, refs) ∧
                          heap_length x ≤ heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
                            EVERY isRef x ∧
                              (∀ (t : tag) (r : List (word_loc α)),
                                  gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) * (dimindex α / 8) < dimword α ∧
                                  STAR
                                      (STAR
                                        (STAR
                                          (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old))))
                                            current conf)
                                          (word_list pa xs))
                                        (word_heap k x conf))
                                      frame (fun2set (m, dm)) ∧
                                    word_gen_gc_partial_move_ref_list ck conf
                                          (k, n2w (gc_shared.recordtype.gc_state.seldef.a s), pa, curr, m, dm, True,
                                            word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                            word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf)),
                                            word_add k (word_mul bytes_in_word (n2w (heap_length x)))) =
                                        (i1, pa1, m1, c1) ∧
                                      LENGTH xs = gc_shared.recordtype.gc_state.seldef.n s ∧
                                        good_dimindex α ∧
                                          LENGTH x < dimword α ∧
                                            data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                              arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) =
                                                dimindex α →
      ∃ xs1 current1,
        STAR
            (STAR
              (STAR
                (STAR (word_heap (word_add curr (word_mul bytes_in_word (n2w (heap_length old)))) current1 conf)
                  (word_heap pa (gc_shared.recordtype.gc_state.seldef.h2 s1) conf))
                (word_list pa1 xs1))
              (word_heap k x1 conf))
            frame (fun2set (m1, dm)) ∧
          heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                (gc_shared.recordtype.gc_state.seldef.heap s1) =
              some (old, current1, refs) ∧
            heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) =
                heap_length (gc_shared.recordtype.gc_state.seldef.heap s) ∧
              c1 ∧
                i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                  gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                    EVERY isRef x1 ∧
                      gc_shared.recordtype.gc_state.seldef.n s =
                          heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1) +
                              gc_shared.recordtype.gc_state.seldef.n s1 +
                            heap_length (gc_shared.recordtype.gc_state.seldef.r4 s1) ∧
                        pa1 =
                          word_add pa
                            (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h2 s1)))) := by
  replayed

/- HOL4: ∀conf state refs state1 refs1.
    gc_move_ref_list conf state refs = (refs1,state1) ⇒
    state1.old = state.old ∧ state1.h1 = state.h1 ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧ state1.r3 = state.r3 ∧ state1.r4 = state.r4 ∧
    heap_length refs = heap_length refs1 ∧ ∀ptr. isSomeDataElement (heap_lookup ptr refs) ⇒ isSomeDataElement (heap_lookup ptr refs1) -/
theorem gc_move_ref_list_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (refs : List (heap_element β γ)) (state1 : gc_state β α) (refs1 : List (heap_element β γ)) :
    gc_move_ref_list conf state refs = (refs1, state1) →
      gc_shared.recordtype.gc_state.seldef.old state1 = gc_shared.recordtype.gc_state.seldef.old state ∧
        gc_shared.recordtype.gc_state.seldef.h1 state1 = gc_shared.recordtype.gc_state.seldef.h1 state ∧
          gc_shared.recordtype.gc_state.seldef.r1 state1 = gc_shared.recordtype.gc_state.seldef.r1 state ∧
            gc_shared.recordtype.gc_state.seldef.r2 state1 = gc_shared.recordtype.gc_state.seldef.r2 state ∧
              gc_shared.recordtype.gc_state.seldef.r3 state1 = gc_shared.recordtype.gc_state.seldef.r3 state ∧
                gc_shared.recordtype.gc_state.seldef.r4 state1 = gc_shared.recordtype.gc_state.seldef.r4 state ∧
                  heap_length refs = heap_length refs1 ∧
                    ∀ (ptr : Nat), isSomeDataElement (heap_lookup ptr refs) → isSomeDataElement (heap_lookup ptr refs1) := by
  hol4 ⟨conf state refs state1 refs1⟩ (recInduct gc_move_ref_list_ind
  \\ once_rewrite_tac [gc_move_ref_list_def]
  \\ fs []
  \\ rpt gen_tac
  \\ strip_tac
  \\ rpt gen_tac
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ fs [heap_length_def, el_length_def]
  \\ simp_ [heap_lookup_def]
  \\ strip_tac
  \\ CASE_TAC
  \\ fs []
  >- simp_ [isSomeDataElement_def]
  \\ CASE_TAC
  \\ fs [el_length_def])

/- HOL4: LENGTH x ≤ heap_length x -/
theorem heap_length_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (x : List (heap_element α β)) :
    LENGTH x ≤ heap_length x := by
  hol4 ⟨⟩ (Induct_on x
  >- fs [LENGTH]
  \\ Cases
  \\ fs [LENGTH, heap_length_def, el_length_def])

/- HOL4: ∀refs s refs' state'.
    gc_move_ref_list gen_conf s refs = (refs',state') ⇒
    (EVERY (is_Ref gen_conf.isRef) refs' ⇔ EVERY (is_Ref gen_conf.isRef) refs) -/
theorem partial_gc_move_ref_list_isRef {α β : Type} [Nonempty α] [Nonempty β] (gen_conf : gen_gc_partial_conf β) (refs : List (heap_element α β)) (s : gc_state α β) (refs' : List (heap_element α β)) (state' : gc_state α β) :
    gc_move_ref_list gen_conf s refs = (refs', state') →
      EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf)) refs' = EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf)) refs := by
  replayed

/- HOL4: (∀t r. f (t,r) ⇔ isMutTag t) ⇒ (EVERY (is_Ref f) refs ⇔ EVERY isRef refs) -/
theorem EVERY_is_Ref_isRef {α β : Type} [Nonempty α] [Nonempty β] (f : tag × α → Prop) (refs : List (heap_element β (tag × α))) :
    (∀ (t : tag) (r : α), f (t, r) = isMutTag t) → EVERY (is_Ref f) refs = EVERY isRef refs := by
  replayed

/- HOL4: ∀m dm curr s1 pa1 m1 i1 frame c1 roots heap roots1 roots1' new.
    partial_gc gen_conf (roots,heap) = (roots1,s1) ∧ s1.ok ∧
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ gen_conf.limit = heap_length heap ∧
    gen_conf.gen_start ≤ gen_conf.refs_start ∧ gen_conf.refs_start ≤ heap_length heap ∧
    ends_with_refs gen_conf.refs_start heap ∧ heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
    conf.len_size + 2 < dimindex (:α) ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    word_gen_gc_partial conf
      (MAP (word_addr conf) roots,curr,new,bytes_in_word * n2w (heap_length heap),m,dm,
       bytes_in_word * n2w gen_conf.gen_start,bytes_in_word * n2w gen_conf.refs_start) = (roots1',i1,pa1,m1,c1) ∧
    (word_heap curr heap conf * word_list_exists new (gen_conf.refs_start − gen_conf.gen_start) * frame)
      (fun2set (m,dm)) ∧ good_dimindex (:α) ∧ conf.len_size + 6 < dimindex (:α) ∧
    arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃xs1 current1 refs1.
      (word_heap curr (s1.old ++ current1 ++ s1.r1) conf * word_heap new s1.h1 conf *
       word_list (new + bytes_in_word * n2w (heap_length s1.h1)) xs1 * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧
      s1.r4 = [] ∧ s1.r3 = [] ∧ s1.r2 = [] ∧ roots1' = MAP (word_addr conf) roots1 ∧
      heap_length s1.heap = heap_length heap ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (s1.old,current1,refs1) ∧ c1 ∧
      i1 = n2w s1.a ∧ pa1 = new + bytes_in_word * n2w (heap_length s1.h1) ∧ s1.n = LENGTH xs1 ∧ partial_len_inv s1 ∧
      heap_length s1.h1 ≤ heap_length current1 ∧
      heap_length s1.h1 + LENGTH xs1 + gen_conf.gen_start = gen_conf.refs_start ∧ EVERY (is_Ref gen_conf.isRef) s1.r1 -/
theorem word_gen_gc_partial_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (m1 : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots1 : List (heap_address (word_loc α))) (roots1' : List (word_loc α)) (new : word α) :
    partial_gc gen_conf (roots, heap) = (roots1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length heap * (dimindex α / 8) < dimword α ∧
              gen_gc_partial_conf.limit gen_conf = heap_length heap ∧
                gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                  gen_gc_partial_conf.refs_start gen_conf ≤ heap_length heap ∧
                    ends_with_refs (gen_gc_partial_conf.refs_start gen_conf) heap ∧
                      heap_length heap * (dimindex α / 8) < dimword α ∧
                        data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                          (∀ (t : tag) (r : List (word_loc α)), gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                            word_gen_gc_partial conf
                                  (MAP (word_addr conf) roots, curr, new, word_mul bytes_in_word (n2w (heap_length heap)),
                                    m, dm, word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                    word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf))) =
                                (roots1', i1, pa1, m1, c1) ∧
                              STAR
                                  (STAR (word_heap curr heap conf)
                                    (word_list_exists new
                                      (gen_gc_partial_conf.refs_start gen_conf - gen_gc_partial_conf.gen_start gen_conf)))
                                  frame (fun2set (m, dm)) ∧
                                good_dimindex α ∧
                                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      ∃ xs1 current1 refs1,
        STAR
            (STAR
              (STAR
                (word_heap curr
                  (APPEND (APPEND (gc_shared.recordtype.gc_state.seldef.old s1) current1)
                    (gc_shared.recordtype.gc_state.seldef.r1 s1))
                  conf)
                (word_heap new (gc_shared.recordtype.gc_state.seldef.h1 s1) conf))
              (word_list
                (word_add new (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1)))))
                xs1))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s1 = [] ∧
              gc_shared.recordtype.gc_state.seldef.r3 s1 = [] ∧
                gc_shared.recordtype.gc_state.seldef.r2 s1 = [] ∧
                  roots1' = MAP (word_addr conf) roots1 ∧
                    heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) = heap_length heap ∧
                      heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                            (gc_shared.recordtype.gc_state.seldef.heap s1) =
                          some (gc_shared.recordtype.gc_state.seldef.old s1, current1, refs1) ∧
                        c1 ∧
                          i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                            pa1 =
                                word_add new
                                  (word_mul bytes_in_word
                                    (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1)))) ∧
                              gc_shared.recordtype.gc_state.seldef.n s1 = LENGTH xs1 ∧
                                partial_len_inv s1 ∧
                                  heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1) ≤ heap_length current1 ∧
                                    heap_length (gc_shared.recordtype.gc_state.seldef.h1 s1) + LENGTH xs1 +
                                          gen_gc_partial_conf.gen_start gen_conf =
                                        gen_gc_partial_conf.refs_start gen_conf ∧
                                      EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf))
                                        (gc_shared.recordtype.gc_state.seldef.r1 s1) := by
  replayed

/- HOL4: ∀m dm curr s1 pa1 m1 i1 frame c1 roots heap roots1 roots1' new.
    partial_gc gen_conf (roots,heap) = (roots1,s1) ∧ s1.ok ∧
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length conf ∧
    heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧ ends_with_refs gen_conf.refs_start heap ∧
    gen_conf.limit = heap_length heap ∧ gen_conf.gen_start ≤ gen_conf.refs_start ∧
    gen_conf.refs_start ≤ heap_length heap ∧ heap_length heap * (dimindex (:α) DIV 8) < dimword (:α) ∧
    conf.len_size + 2 < dimindex (:α) ∧ (∀t r. gen_conf.isRef (t,r) ⇔ isMutTag t) ∧
    word_gen_gc_partial_full conf
      (MAP (word_addr conf) roots,curr,new,bytes_in_word * n2w (heap_length heap),m,dm,
       bytes_in_word * n2w gen_conf.gen_start,bytes_in_word * n2w gen_conf.refs_start) = (roots1',i1,pa1,m1,c1) ∧
    (word_heap curr heap conf * word_list_exists new (heap_length heap) * frame) (fun2set (m,dm)) ∧ good_dimindex (:α) ∧
    conf.len_size + 6 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
    ∃current1 refs1.
      (word_heap curr s1.old conf * word_heap (curr + bytes_in_word * n2w (heap_length s1.old)) s1.h1 conf *
       word_list_exists pa1 s1.n * word_heap (pa1 + bytes_in_word * n2w s1.n) s1.r1 conf *
       word_list_exists new (heap_length heap) * frame) (fun2set (m1,dm)) ∧ s1.h2 = [] ∧ s1.r4 = [] ∧ s1.r3 = [] ∧
      s1.r2 = [] ∧ roots1' = MAP (word_addr conf) roots1 ∧ heap_length s1.heap = heap_length heap ∧
      heap_segment (gen_conf.gen_start,gen_conf.refs_start) s1.heap = SOME (s1.old,current1,refs1) ∧ c1 ∧
      i1 = n2w s1.a ∧ pa1 = curr + bytes_in_word * n2w (heap_length (s1.old ++ s1.h1)) ∧ partial_len_inv s1 ∧
      EVERY (is_Ref gen_conf.isRef) s1.r1 -/
theorem word_gen_gc_partial_full_thm {α : Type} [Nonempty α] (gen_conf : gen_gc_partial_conf (tag × List (word_loc α))) (conf : config) (m : word α → word_loc α) (dm : word α → Prop) (curr : word α) (s1 : gc_state (word_loc α) (tag × List (word_loc α))) (pa1 : word α) (m1 : word α → word_loc α) (i1 : word α) (frame : (word α × word_loc α → Prop) → Prop) (c1 : Prop) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots1 : List (heap_address (word_loc α))) (roots1' : List (word_loc α)) (new : word α) :
    partial_gc gen_conf (roots, heap) = (roots1, s1) ∧
        gc_shared.recordtype.gc_state.seldef.ok s1 ∧
          heap_length heap ≤ dimword α / 2 ^ shift_length conf ∧
            heap_length heap * (dimindex α / 8) < dimword α ∧
              ends_with_refs (gen_gc_partial_conf.refs_start gen_conf) heap ∧
                gen_gc_partial_conf.limit gen_conf = heap_length heap ∧
                  gen_gc_partial_conf.gen_start gen_conf ≤ gen_gc_partial_conf.refs_start gen_conf ∧
                    gen_gc_partial_conf.refs_start gen_conf ≤ heap_length heap ∧
                      heap_length heap * (dimindex α / 8) < dimword α ∧
                        data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                          (∀ (t : tag) (r : List (word_loc α)), gen_gc_partial_conf.isRef gen_conf (t, r) = isMutTag t) ∧
                            word_gen_gc_partial_full conf
                                  (MAP (word_addr conf) roots, curr, new, word_mul bytes_in_word (n2w (heap_length heap)),
                                    m, dm, word_mul bytes_in_word (n2w (gen_gc_partial_conf.gen_start gen_conf)),
                                    word_mul bytes_in_word (n2w (gen_gc_partial_conf.refs_start gen_conf))) =
                                (roots1', i1, pa1, m1, c1) ∧
                              STAR (STAR (word_heap curr heap conf) (word_list_exists new (heap_length heap))) frame
                                  (fun2set (m, dm)) ∧
                                good_dimindex α ∧
                                  data_to_word.recordtype.config.seldef.len_size conf + 6 < dimindex α ∧
                                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      ∃ current1 refs1,
        STAR
            (STAR
              (STAR
                (STAR
                  (STAR (word_heap curr (gc_shared.recordtype.gc_state.seldef.old s1) conf)
                    (word_heap
                      (word_add curr
                        (word_mul bytes_in_word (n2w (heap_length (gc_shared.recordtype.gc_state.seldef.old s1)))))
                      (gc_shared.recordtype.gc_state.seldef.h1 s1) conf))
                  (word_list_exists pa1 (gc_shared.recordtype.gc_state.seldef.n s1)))
                (word_heap (word_add pa1 (word_mul bytes_in_word (n2w (gc_shared.recordtype.gc_state.seldef.n s1))))
                  (gc_shared.recordtype.gc_state.seldef.r1 s1) conf))
              (word_list_exists new (heap_length heap)))
            frame (fun2set (m1, dm)) ∧
          gc_shared.recordtype.gc_state.seldef.h2 s1 = [] ∧
            gc_shared.recordtype.gc_state.seldef.r4 s1 = [] ∧
              gc_shared.recordtype.gc_state.seldef.r3 s1 = [] ∧
                gc_shared.recordtype.gc_state.seldef.r2 s1 = [] ∧
                  roots1' = MAP (word_addr conf) roots1 ∧
                    heap_length (gc_shared.recordtype.gc_state.seldef.heap s1) = heap_length heap ∧
                      heap_segment (gen_gc_partial_conf.gen_start gen_conf, gen_gc_partial_conf.refs_start gen_conf)
                            (gc_shared.recordtype.gc_state.seldef.heap s1) =
                          some (gc_shared.recordtype.gc_state.seldef.old s1, current1, refs1) ∧
                        c1 ∧
                          i1 = n2w (gc_shared.recordtype.gc_state.seldef.a s1) ∧
                            pa1 =
                                word_add curr
                                  (word_mul bytes_in_word
                                    (n2w
                                      (heap_length
                                        (APPEND (gc_shared.recordtype.gc_state.seldef.old s1)
                                          (gc_shared.recordtype.gc_state.seldef.h1 s1))))) ∧
                              partial_len_inv s1 ∧
                                EVERY (is_Ref (gen_gc_partial_conf.isRef gen_conf))
                                  (gc_shared.recordtype.gc_state.seldef.r1 s1) := by
  replayed

/- HOL4: gen_starts_in_store c gens x ⇒ ∃w. x = SOME (Word w) -/
theorem gen_starts_in_store_IMP_SOME_Word {α : Type} [Nonempty α] (c : config) (gens : gen_state) (x : Option (word_loc α)) :
    gen_starts_in_store c gens x → ∃ w, x = some (Word w) := by
  hol4 ⟨⟩ (Cases_on x
  \\ fs [gen_starts_in_store_def]
  \\ Cases_on x'
  \\ fs [gen_starts_in_store_def])

/- HOL4: glob_real_inv c other (SOME w) (SOME (glob_real c other w)) ⇔ isWord w -/
theorem glob_real_inv {α : Type} [Nonempty α] (c : config) (other : word α) (w : word_loc α) :
    glob_real_inv c other (some w) (some (glob_real c other w)) = isWord w := by
  hol4 ⟨⟩ (Cases_on w
  \\ fs [wordSem.isWord_def, glob_real_def]
  \\ fs [glob_real_inv_def])

/- HOL4: abs_ml_inv c (v::MAP FST stack) refs (v'::xs,heap,be,a,sp,sp1,gens) limit ts ∧ good_dimindex (:α) ∧
  heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧ word_addr c v' = s⟨Globals⟩ ∧
  LIST_REL (λv w. word_addr c v = w) xs (MAP SND stack) ∧
  full_gc (v'::xs,heap,limit) = (roots2,heap2,heap_length heap2,T) ∧ c.gc_kind = Simple ⇒
  ∃stack1 m1 s1 v xs.
    word_gc_fun c (MAP SND stack,m,dm,s) = SOME (stack1,m1,s1) ∧
    heap_in_memory_store (heap2 ++ heap_expand (limit − heap_length heap2)) (heap_length heap2)
      (limit − heap_length heap2) 0 gens c s1 m1 dm limit ∧ roots2 = v::xs ∧ word_addr c v = s1⟨Globals⟩ ∧
    LIST_REL (λv w. word_addr c v = w) xs (MAP SND (ZIP (MAP FST stack,stack1))) ∧ LENGTH stack1 = LENGTH stack -/
theorem word_gc_fun_lemma_Simple {α : Type} [Nonempty α] (c : config) (v : dataSem.v) (stack : List (dataSem.v × word_loc α)) (refs : spt (ref dataSem.v)) (v' : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (s : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (roots2 : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    abs_ml_inv c (v :: MAP Prod.fst stack) refs (v' :: xs, heap, be, a, sp, sp1, gens) limit ts ∧
        good_dimindex α ∧
          heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧
            word_addr c v' = FAPPLY s Globals ∧
              LIST_REL (fun v w => word_addr c v = w) xs (MAP Prod.snd stack) ∧
                full_gc (v' :: xs, heap, limit) = (roots2, heap2, heap_length heap2, True) ∧
                  data_to_word.recordtype.config.seldef.gc_kind c = Simple →
      ∃ stack1 m1 s1 v xs,
        word_gc_fun c (MAP Prod.snd stack, m, dm, s) = some (stack1, m1, s1) ∧
          heap_in_memory_store (APPEND heap2 (heap_expand (limit - heap_length heap2))) (heap_length heap2)
              (limit - heap_length heap2) 0 gens c s1 m1 dm limit ∧
            roots2 = v :: xs ∧
              word_addr c v = FAPPLY s1 Globals ∧
                LIST_REL (fun v w => word_addr c v = w) xs (MAP Prod.snd (ZIP (MAP Prod.fst stack, stack1))) ∧
                  LENGTH stack1 = LENGTH stack := by
  replayed

/- HOL4: heap_segment (m,n) heap = SOME (x1,x2,x3) ⇒
  heap_split m heap = SOME (x1,x2 ++ x3) ∧ heap_split n heap = SOME (x1 ++ x2,x3) -/
theorem heap_segment_IMP_split {α β : Type} [Nonempty α] [Nonempty β] (m : Nat) (n : Nat) (heap : List (heap_element α β)) (x1 : List (heap_element α β)) (x2 : List (heap_element α β)) (x3 : List (heap_element α β)) :
    heap_segment (m, n) heap = some (x1, x2, x3) →
      heap_split m heap = some (x1, APPEND x2 x3) ∧ heap_split n heap = some (APPEND x1 x2, x3) := by
  replayed

/- HOL4: ∀heap n h1 h2. heap_split n heap = SOME (h1,h2) ⇒ heap_length h1 = n -/
theorem heap_split_IMP_heap_length {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split n heap = some (h1, h2) → heap_length h1 = n := by
  hol4 ⟨heap n h1 h2⟩ (Induct
  \\ fs [heap_split_def]
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ res_tac
  \\ fs [heap_length_def])

/- HOL4: ∀h1 h2 a. heap_split a (h1 ++ h2) = SOME (h1,h2) ⇔ a = heap_length h1 -/
theorem heap_split_APPEND_EQ {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) :
    (heap_split a (APPEND h1 h2) = some (h1, h2)) = (a = heap_length h1) := by
  hol4 ⟨h1 h2 a⟩ (rw_ []
  \\ eq_tac
  \\ rw_ []
  >- (drule heap_split_IMP_heap_length
   \\ fs [])
  \\ fs [heap_split_APPEND_if])

/- HOL4: ∀heap n h1 h2. heap_split n heap = SOME (h1,h2) ⇒ heap = h1 ++ h2 -/
theorem heap_split_IMP_APPEND {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split n heap = some (h1, h2) → heap = APPEND h1 h2 := by
  hol4 ⟨heap n h1 h2⟩ (Induct
  \\ fs [heap_split_def]
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ res_tac)

/- HOL4: heap_length m = 0 ⇔ m = [] -/
theorem heap_length_nil {α β : Type} [Nonempty α] [Nonempty β] (m : List (heap_element α β)) :
    (heap_length m = 0) = (m = []) := by
  hol4 ⟨⟩ (Cases_on m
  \\ fs [heap_length_def, el_length_def])

/- HOL4: abs_ml_inv c stack refs (xs,heap,be,a,sp,sp1,GenState n (t::ts)) (heap_length heap) tss ∧
  c.gc_kind = Generational (y::ys) ∧ heap_split (a + sp + sp1) heap = SOME (h1,h2) ⇒
  EVERY isDataElement h2 ∧ heap_length (FILTER isDataElement heap) = a + heap_length h2 -/
theorem abs_ml_inv_GenState_IMP_heap_length_FILTER {α : Type} [Nonempty α] (c : config) (stack : List v) (refs : spt (ref v)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (n : Nat) (t : Nat) (ts : List Nat) (tss : Nat) (y : Nat) (ys : List Nat) (h1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (h2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    abs_ml_inv c stack refs (xs, heap, be, a, sp, sp1, gen_state.GenState n (t :: ts)) (heap_length heap) tss ∧
        data_to_word.recordtype.config.seldef.gc_kind c = Generational (y :: ys) ∧
          heap_split (a + sp + sp1) heap = some (h1, h2) →
      EVERY isDataElement h2 ∧ heap_length (FILTER isDataElement heap) = a + heap_length h2 := by
  replayed

/- HOL4: a ≤₊ bytes_in_word * n2w n ∧ good_dimindex (:α) ⇒ a ≤₊ new_trig (bytes_in_word * n2w n) a x -/
theorem new_trig_ok {α : Type} [Nonempty α] (a : word α) (n : Nat) (x : List Nat) :
    word_ls a (word_mul bytes_in_word (n2w n)) ∧ good_dimindex α →
      word_ls a (new_trig (word_mul bytes_in_word (n2w n)) a x) := by
  replayed

/- HOL4: byte_aligned w ∧ good_dimindex (:α) ⇒ ∃v. w = bytes_in_word * v -/
theorem byte_aligned_IMP_bytes_in_word {α : Type} [Nonempty α] (w : word α) :
    byte_aligned w ∧ good_dimindex α → ∃ v, w = word_mul bytes_in_word v := by
  replayed

/- HOL4: w2n (k * bytes_in_word) ≤ w2n (bytes_in_word * n2w n) ∧ good_dimindex (:α) ⇒
  ∃l. k * bytes_in_word = n2w l * bytes_in_word ∧ l ≤ n -/
theorem MULT_bytes_in_word_LESS_EQ_IMP {α : Type} [Nonempty α] (k : word α) (n : Nat) :
    w2n (word_mul k bytes_in_word) ≤ w2n (word_mul bytes_in_word (n2w n) : word α) ∧ good_dimindex α →
      ∃ l, word_mul k bytes_in_word = word_mul (n2w l) bytes_in_word ∧ l ≤ n := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ ∃k. new_trig (bytes_in_word * n2w n) a22 a33 = bytes_in_word * n2w k ∧ k ≤ n -/
theorem new_trig_LESS_EQ {α : Type} [Nonempty α] (n : Nat) (a22 : word α) (a33 : List Nat) :
    good_dimindex α → ∃ k, new_trig (word_mul bytes_in_word (n2w n)) a22 a33 = word_mul bytes_in_word (n2w k) ∧ k ≤ n := by
  replayed

/- HOL4: abs_ml_inv c (v::MAP FST stack) refs (v'::xs,heap,be,a,sp,sp1,gens) limit ts ∧ good_dimindex (:α) ∧
  heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧ word_addr c v' = s⟨Globals⟩ ∧
  LIST_REL (λv w. word_addr c v = w) xs (MAP SND stack) ∧
  gc_combined (make_gc_conf limit) c.gc_kind (v'::xs,heap,gens,a + sp + sp1,do_partial c s) =
  (roots2,heap2,a2,n2,gens2,T) ⇒
  ∃stack1 m1 s1 k2 k3 v xs.
    word_gc_fun c (MAP SND stack,m,dm,s) = SOME (stack1,m1,s1) ∧
    heap_in_memory_store heap2 a2 k2 k3 gens2 c s1 m1 dm limit ∧ k2 + k3 = n2 ∧
    (∀l. FLOOKUP s AllocSize = SOME (Word (alloc_size k)) ∧ c.gc_kind = Generational l ∧ word_gen_gc_can_do_partial l s ⇒
         has_space (Word (alloc_size k)) <|store := s1|> = SOME T) ∧ (c.gc_kind = None ∨ c.gc_kind = Simple ⇒ k3 = 0) ∧
    (∀l k.
       FLOOKUP s AllocSize = SOME (Word (alloc_size k)) ∧ c.gc_kind = Generational l ∧ ¬word_gen_gc_can_do_partial l s ∧
       k ≤ n2 ⇒
       k ≤ k2) ∧ roots2 = v::xs ∧ word_addr c v = s1⟨Globals⟩ ∧
    LIST_REL (λv w. word_addr c v = w) xs (MAP SND (ZIP (MAP FST stack,stack1))) ∧ LENGTH stack1 = LENGTH stack -/
theorem word_gc_fun_lemma {α γ δ : Type} [Nonempty α] [Nonempty γ] [Nonempty δ] (c : config) (v : dataSem.v) (stack : List (dataSem.v × word_loc α)) (refs : spt (ref dataSem.v)) (v' : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (s : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (roots2 : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a2 : Nat) (n2 : Nat) (gens2 : gen_state) (k : Nat) :
    abs_ml_inv c (v :: MAP Prod.fst stack) refs (v' :: xs, heap, be, a, sp, sp1, gens) limit ts ∧
        good_dimindex α ∧
          heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧
            word_addr c v' = FAPPLY s Globals ∧
              LIST_REL (fun v w => word_addr c v = w) xs (MAP Prod.snd stack) ∧
                gc_combined (make_gc_conf limit) (data_to_word.recordtype.config.seldef.gc_kind c)
                    (v' :: xs, heap, gens, a + sp + sp1, do_partial c s) =
                  (roots2, heap2, a2, n2, gens2, True) →
      ∃ stack1 m1 s1 k2 k3 v xs,
        (word_gc_fun c : wordSem.gc_fun_type α) (MAP Prod.snd stack, m, dm, s) = some (stack1, m1, s1) ∧
          heap_in_memory_store heap2 a2 k2 k3 gens2 c s1 m1 dm limit ∧
            k2 + k3 = n2 ∧
              (∀ (l : List Nat),
                  FLOOKUP s AllocSize = some (Word (alloc_size k)) ∧
                      data_to_word.recordtype.config.seldef.gc_kind c = Generational l ∧ word_gen_gc_can_do_partial l s →
                    has_space (Word (alloc_size k) : word_loc α) { (ARB : wordSem.state α γ δ) with store := s1 } =
                      some True) ∧
                (data_to_word.recordtype.config.seldef.gc_kind c = None ∨
                      data_to_word.recordtype.config.seldef.gc_kind c = Simple →
                    k3 = 0) ∧
                  (∀ (l : List Nat) (k : Nat),
                      FLOOKUP s AllocSize = some (Word (alloc_size k)) ∧
                          data_to_word.recordtype.config.seldef.gc_kind c = Generational l ∧
                            ¬word_gen_gc_can_do_partial l s ∧ k ≤ n2 →
                        k ≤ k2) ∧
                    roots2 = v :: xs ∧
                      word_addr c v = FAPPLY s1 Globals ∧
                        LIST_REL (fun v w => word_addr c v = w) xs
                            (MAP (Prod.snd : dataSem.v × word_loc α → word_loc α) (ZIP (MAP Prod.fst stack, stack1))) ∧
                          LENGTH stack1 = LENGTH stack := by
  replayed

/- HOL4: abs_ml_inv c xs refs (ys,heap2,be,a2,k2 + k3,0,gens2) limit ts ∧ c.gc_kind = Generational l ⇒ abs_ml_inv c xs refs (ys,heap2,be,a2,k2,k3,gens2) limit ts -/
theorem abs_ml_inv_ADD {α : Type} [Nonempty α] (c : config) (xs : List v) (refs : spt (ref v)) (ys : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a2 : Nat) (k2 : Nat) (k3 : Nat) (gens2 : gen_state) (limit : Nat) (ts : Nat) (l : List Nat) :
    abs_ml_inv c xs refs (ys, heap2, be, a2, k2 + k3, 0, gens2) limit ts ∧
        data_to_word.recordtype.config.seldef.gc_kind c = Generational l →
      abs_ml_inv c xs refs (ys, heap2, be, a2, k2, k3, gens2) limit ts := by
  hol4 ⟨⟩ (fs [abs_ml_inv_def, gc_kind_inv_def]
  \\ rw_ []
  \\ fs [gen_state_ok_def])

/- HOL4: w2n (bytes_in_word * n2w k2) < w2n (alloc_size k) ⇒
  k2 * (dimindex (:α) DIV 8) < dimword (:α) ∧ good_dimindex (:α) ⇒
  k2 < k -/
theorem alloc_size_check {α : Type} [Nonempty α] (k2 : Nat) (k : Nat) :
    w2n (word_mul bytes_in_word (n2w k2) : word α) < w2n (alloc_size k : word α) →
      k2 * (dimindex α / (8 : Nat)) < dimword α ∧ good_dimindex α → k2 < k := by
  replayed

/- HOL4: alloc_size k ≤₊ bytes_in_word * n2w sp1 ∧ sp1 * (dimindex (:α) DIV 8) < dimword (:α) ∧ good_dimindex (:α) ⇒ k ≤ sp1 -/
theorem alloc_size_LEQ_IMP {α : Type} [Nonempty α] (k : Nat) (sp1 : Nat) :
    word_ls (alloc_size k : word α) (word_mul bytes_in_word (n2w sp1)) ∧
        sp1 * (dimindex α / (8 : Nat)) < dimword α ∧ good_dimindex α →
      k ≤ sp1 := by
  replayed

/- HOL4: good_dimindex (:α) ∧ heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ((v,s⟨Globals⟩)::stack) ⇒
  ∃stack1 m1 s1 heap1 a1 sp1 sp2 gens2 v1 xs.
    word_gc_fun c (MAP SND stack,m,dm,s) = SOME (stack1,m1,s1) ∧
    heap_in_memory_store heap1 a1 sp1 sp2 gens2 c s1 m1 dm limit ∧
    abs_ml_inv c (v::MAP FST (ZIP (MAP FST stack,stack1))) refs (v1::xs,heap1,be,a1,sp1,sp2,gens2) limit ts ∧
    word_addr c v1 = s1⟨Globals⟩ ∧ LIST_REL (λv w. word_addr c v = w) xs (MAP SND (ZIP (MAP FST stack,stack1))) ∧
    (FLOOKUP s AllocSize = SOME (Word (alloc_size k)) ∧ has_space (Word (alloc_size k)) (t with store := s1) = SOME F ∧
     c.gc_kind ≠ None ⇒
     sp1 + sp2 < k ∧ all_reachable_from_roots (v1::xs) heap1 ∧ heap_length heap1 = data_length heap1 + sp1 + sp2) -/
theorem word_gc_fun_correct {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (c : config) (s : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (limit : Nat) (be : Prop) (ts : Nat) (refs : spt (ref v)) (v : dataSem.v) (stack : List (dataSem.v × word_loc α)) (k : Nat) (t : wordSem.state α β γ) :
    good_dimindex α ∧
        heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧
          word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs ((v, FAPPLY s Globals) :: stack) →
      ∃ stack1 m1 s1 heap1 a1 sp1 sp2 gens2 v1 xs,
        (word_gc_fun c : wordSem.gc_fun_type α) (MAP Prod.snd stack, m, dm, s) = some (stack1, m1, s1) ∧
          heap_in_memory_store heap1 a1 sp1 sp2 gens2 c s1 m1 dm limit ∧
            abs_ml_inv c (v :: MAP (Prod.fst : dataSem.v × word_loc α → dataSem.v) (ZIP (MAP Prod.fst stack, stack1)))
                refs (v1 :: xs, heap1, be, a1, sp1, sp2, gens2) limit ts ∧
              word_addr c v1 = FAPPLY s1 Globals ∧
                LIST_REL (fun v w => word_addr c v = w) xs
                    (MAP (Prod.snd : dataSem.v × word_loc α → word_loc α) (ZIP (MAP Prod.fst stack, stack1))) ∧
                  (FLOOKUP s AllocSize = some (Word (alloc_size k)) ∧
                      has_space (Word (alloc_size k) : word_loc α) { t with store := s1 } = some False ∧
                        ¬data_to_word.recordtype.config.seldef.gc_kind c = None →
                    sp1 + sp2 < k ∧
                      all_reachable_from_roots (v1 :: xs) heap1 ∧ heap_length heap1 = data_length heap1 + sp1 + sp2) := by
  replayed

/- HOL4: code_oracle_rel c scc sco ts⟨NextFree ↦ x⟩ tcc tco cb db ⇔ code_oracle_rel c scc sco ts tcc tco cb db -/
theorem code_oracle_rel_NextFree {α β γ δ ε φ ζ η : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] [Nonempty ζ] [Nonempty η] (c : config) (scc : α → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (sco : β → γ × List (Nat × Nat × dataLang.prog × δ)) (ts : fmap store_name (word_loc ε)) (x : word_loc ε) (tcc : α → List (Nat × Nat × wordLang.prog × metadata) → Option (List (word (Fin 8)) × List (word φ) × α)) (tco : β → γ × List (Nat × Nat × wordLang.prog × δ)) (cb : buffer ε ζ) (db : buffer ε η) :
    code_oracle_rel c scc sco (FUPDATE ts (NextFree, x)) tcc tco cb db = code_oracle_rel c scc sco ts tcc tco cb db := by
  hol4 ⟨⟩ (rw_ [code_oracle_rel_def, FLOOKUP_UPDATE])
attribute [hol_ss] code_oracle_rel_NextFree

/- HOL4: ∀c l1 l2 s t v1 locs.
    state_rel c l1 l2 s t v1 locs ⇔
    t.ffi = s.ffi ∧ t.clock = s.clock ∧ arch_width_bits s.arch_width = dimindex (:α) ∧ t.handler = s.handler ∧
    t.gc_fun = word_gc_fun c ∧ code_rel c s.code t.code ∧
    code_oracle_rel c s.compile s.compile_oracle t.store t.compile t.compile_oracle t.code_buffer t.data_buffer ∧
    good_dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ IS_SOME s.tstamps ∧ EVERY (λn. n ∈ FDOM t.store) [Globals] ∧
    (v1 = NONE ⇒ lookup 0 t.locals = SOME (Loc l1 l2)) ∧
    (∀n. IS_SOME (lookup n s.locals) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ∧ LIST_REL stack_rel s.stack t.stack ∧
    LIST_REL contains_loc t.stack locs ∧ option_le (OPTION_MAP2 $+ (stack_size t.stack) t.locals_size) t.stack_max ∧
    option_le t.stack_max s.stack_max ∧ t.stack_size = s.stack_frame_sizes ∧ t.locals_size = s.locals_size ∧
    limits_inv s.limits (FLOOKUP t.store HeapLength) t.stack_limit c.len_size c.has_fp_ops c.has_fp_tern ∧
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((case v1 of NONE => [] | SOME vs => vs) ++ join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++
       [(the_global s.global,t.store⟨Globals⟩)] ++ flat s.stack t.stack) -/
theorem state_rel_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (v1 : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t v1 locs =
      (wordSem.state.ffi t = dataSem.state.ffi s ∧
        wordSem.state.clock t = dataSem.state.clock s ∧
          arch_width_bits (dataSem.state.arch_width s) = dimindex α ∧
            wordSem.state.handler t = dataSem.state.handler s ∧
              wordSem.state.gc_fun t = word_gc_fun c ∧
                code_rel c (dataSem.state.code s) (wordSem.state.code t) ∧
                  code_oracle_rel c (dataSem.state.compile s) (dataSem.state.compile_oracle s) (wordSem.state.store t)
                      (wordSem.state.compile t) (wordSem.state.compile_oracle t) (wordSem.state.code_buffer t)
                      (wordSem.state.data_buffer t) ∧
                    good_dimindex α ∧
                      shift_length c < dimindex α ∧
                        IS_SOME (dataSem.state.tstamps s) ∧
                          EVERY (fun n => IN n (FDOM (wordSem.state.store t))) [Globals] ∧
                            (v1 = none → lookup 0 (wordSem.state.locals t) = some (Loc l1 l2)) ∧
                              (∀ (n : Nat),
                                  IS_SOME (lookup n (dataSem.state.locals s)) →
                                    IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) ∧
                                LIST_REL stack_rel (dataSem.state.stack s) (wordSem.state.stack t) ∧
                                  LIST_REL contains_loc (wordSem.state.stack t) locs ∧
                                    option_le
                                        (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                                          (wordSem.state.locals_size t))
                                        (wordSem.state.stack_max t) ∧
                                      option_le (wordSem.state.stack_max t) (dataSem.state.stack_max s) ∧
                                        wordSem.state.stack_size t = dataSem.state.stack_frame_sizes s ∧
                                          wordSem.state.locals_size t = dataSem.state.locals_size s ∧
                                            limits_inv (dataSem.state.limits s)
                                                (FLOOKUP (wordSem.state.store t) HeapLength) (wordSem.state.stack_limit t)
                                                (data_to_word.recordtype.config.seldef.len_size c)
                                                (data_to_word.recordtype.config.seldef.has_fp_ops c)
                                                (data_to_word.recordtype.config.seldef.has_fp_tern c) ∧
                                              memory_rel c (wordSem.state.be t) (THE (dataSem.state.tstamps s))
                                                (dataSem.state.refs s) (dataSem.state.space s) (wordSem.state.store t)
                                                (wordSem.state.memory t) (wordSem.state.mdomain t)
                                                (APPEND
                                                  (APPEND
                                                    (APPEND
                                                      (match v1 with
                                                      | none => []
                                                      | some vs => vs)
                                                      (join_env (dataSem.state.locals s)
                                                        (toAList
                                                          (inter (wordSem.state.locals t)
                                                            (adjust_set (dataSem.state.locals s))))))
                                                    [(the_global (dataSem.state.global s),
                                                        FAPPLY (wordSem.state.store t) Globals)])
                                                  (flat (dataSem.state.stack s) (wordSem.state.stack t)))) := by
  replayed_by_kernel

/- HOL4: ∀c l1 l2 s t v1 locs.
    state_rel c l1 l2 s t v1 locs ⇔
    t.ffi = s.ffi ∧ t.clock = s.clock ∧ arch_width_bits s.arch_width = dimindex (:α) ∧ t.handler = s.handler ∧
    t.gc_fun = word_gc_fun c ∧ code_rel c s.code t.code ∧
    code_oracle_rel c s.compile s.compile_oracle t.store t.compile t.compile_oracle t.code_buffer t.data_buffer ∧
    good_dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ IS_SOME s.tstamps ∧ EVERY (λn. n ∈ FDOM t.store) [Globals] ∧
    (v1 = NONE ⇒ lookup 0 t.locals = SOME (Loc l1 l2)) ∧
    (∀n. IS_SOME (lookup n s.locals) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ∧ LIST_REL stack_rel s.stack t.stack ∧
    LIST_REL contains_loc t.stack locs ∧ option_le (OPTION_MAP2 $+ (stack_size t.stack) t.locals_size) t.stack_max ∧
    option_le t.stack_max s.stack_max ∧ t.stack_size = s.stack_frame_sizes ∧ t.locals_size = s.locals_size ∧
    limits_inv s.limits (FLOOKUP t.store HeapLength) t.stack_limit c.len_size c.has_fp_ops c.has_fp_tern ∧
    ∃heap limit a sp sp1 gens.
      heap_in_memory_store heap a sp sp1 gens c t.store t.memory t.mdomain limit ∧
      word_ml_inv (heap,t.be,a,sp,sp1,gens) limit (THE s.tstamps) c s.refs
        ((case v1 of NONE => [] | SOME vs => vs) ++
         join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++
         [(the_global s.global,t.store⟨Globals⟩)] ++ flat s.stack t.stack) ∧
      (limit + 3) * (dimindex (:α) DIV 8) + 1 < dimword (:α) ∧ s.space ≤ sp -/
theorem state_rel_def {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (v1 : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t v1 locs =
      (wordSem.state.ffi t = dataSem.state.ffi s ∧
        wordSem.state.clock t = dataSem.state.clock s ∧
          arch_width_bits (dataSem.state.arch_width s) = dimindex α ∧
            wordSem.state.handler t = dataSem.state.handler s ∧
              wordSem.state.gc_fun t = word_gc_fun c ∧
                code_rel c (dataSem.state.code s) (wordSem.state.code t) ∧
                  code_oracle_rel c (dataSem.state.compile s) (dataSem.state.compile_oracle s) (wordSem.state.store t)
                      (wordSem.state.compile t) (wordSem.state.compile_oracle t) (wordSem.state.code_buffer t)
                      (wordSem.state.data_buffer t) ∧
                    good_dimindex α ∧
                      shift_length c < dimindex α ∧
                        IS_SOME (dataSem.state.tstamps s) ∧
                          EVERY (fun n => IN n (FDOM (wordSem.state.store t))) [Globals] ∧
                            (v1 = none → lookup 0 (wordSem.state.locals t) = some (Loc l1 l2)) ∧
                              (∀ (n : Nat),
                                  IS_SOME (lookup n (dataSem.state.locals s)) →
                                    IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) ∧
                                LIST_REL stack_rel (dataSem.state.stack s) (wordSem.state.stack t) ∧
                                  LIST_REL contains_loc (wordSem.state.stack t) locs ∧
                                    option_le
                                        (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                                          (wordSem.state.locals_size t))
                                        (wordSem.state.stack_max t) ∧
                                      option_le (wordSem.state.stack_max t) (dataSem.state.stack_max s) ∧
                                        wordSem.state.stack_size t = dataSem.state.stack_frame_sizes s ∧
                                          wordSem.state.locals_size t = dataSem.state.locals_size s ∧
                                            limits_inv (dataSem.state.limits s)
                                                (FLOOKUP (wordSem.state.store t) HeapLength) (wordSem.state.stack_limit t)
                                                (data_to_word.recordtype.config.seldef.len_size c)
                                                (data_to_word.recordtype.config.seldef.has_fp_ops c)
                                                (data_to_word.recordtype.config.seldef.has_fp_tern c) ∧
                                              ∃ heap limit a sp sp1 gens,
                                                heap_in_memory_store heap a sp sp1 gens c (wordSem.state.store t)
                                                    (wordSem.state.memory t) (wordSem.state.mdomain t) limit ∧
                                                  word_ml_inv (heap, wordSem.state.be t, a, sp, sp1, gens) limit
                                                      (THE (dataSem.state.tstamps s)) c (dataSem.state.refs s)
                                                      (APPEND
                                                        (APPEND
                                                          (APPEND
                                                            (match v1 with
                                                            | none => []
                                                            | some vs => vs)
                                                            (join_env (dataSem.state.locals s)
                                                              (toAList
                                                                (inter (wordSem.state.locals t)
                                                                  (adjust_set (dataSem.state.locals s))))))
                                                          [(the_global (dataSem.state.global s),
                                                              FAPPLY (wordSem.state.store t) Globals)])
                                                        (flat (dataSem.state.stack s) (wordSem.state.stack t))) ∧
                                                    (limit + 3) * (dimindex α / 8) + 1 < dimword α ∧
                                                      dataSem.state.space s ≤ sp) := by
  replayed_by_kernel

/- HOL4: state_rel a b c s1 s2 d e ⇒ state_rel a b c (s1 with clock := k) (s2 with clock := k) d e -/
theorem state_rel_with_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : config) (b : Nat) (c : Nat) (s1 : dataSem.state α β) (s2 : wordSem.state γ α β) (d : Option (List (v × word_loc γ))) (e : List (Nat × Nat)) (k : Nat) :
    state_rel a b c s1 s2 d e → state_rel a b c { s1 with clock := k } { s2 with clock := k } d e := by
  hol4 ⟨⟩ (rw_ [state_rel_def]
  \\ fs [])

/- HOL4: state_rel a b c s1 s2 d e ⇒ state_rel a b c s1 (s2 with fp_regs := f) d e -/
theorem state_rel_with_fp_regs {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (a : config) (b : Nat) (c : Nat) (s1 : dataSem.state γ ffi) (s2 : wordSem.state α γ ffi) (d : Option (List (v × word_loc α))) (e : List (Nat × Nat)) (f : fmap Nat (word (Fin 64))) :
    state_rel a b c s1 s2 d e → state_rel a b c s1 { s2 with fp_regs := f } d e := by
  hol4 ⟨⟩ (rw_ [state_rel_def]
  \\ fs [])

/- HOL4: state_rel a b c s1 s2 d e ⇒ state_rel a b c (s1 with ptr_eq_oracle := f) s2 d e -/
theorem state_rel_with_ptr_eq_oracle {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (a : config) (b : Nat) (c : Nat) (s1 : dataSem.state γ ffi) (s2 : wordSem.state α γ ffi) (d : Option (List (v × word_loc α))) (e : List (Nat × Nat)) (f : Nat → Nat → Prop) :
    state_rel a b c s1 s2 d e → state_rel a b c { s1 with ptr_eq_oracle := f } s2 d e := by
  hol4 ⟨⟩ (rw_ [state_rel_def]
  \\ fs [])

/- HOL4: flat [] xs = [] -/
theorem flat_NIL {α : Type} [Nonempty α] (xs : List (stack_frame α)) : flat [] xs = [] := by
  hol4 ⟨⟩ (Cases_on xs
  \\ fs [flat_def])

/- HOL4: blocks_unique v (all_vs LN []) -/
theorem blocks_unique_empty (v : Nat) : blocks_unique v (all_vs LN []) := by
  replayed

/- HOL4: t.ffi = ffi ∧ t.handler = 0 ∧ t.gc_fun = word_gc_fun c ∧ code_rel c code t.code ∧
  code_oracle_rel c cc co t.store t.compile t.compile_oracle t.code_buffer t.data_buffer ∧ good_dimindex (:α) ∧
  lookup 0 t.locals = SOME (Loc l1 l2) ∧ t.stack = [] ∧ t.stack_max = SOME 1 ∧ t.locals_size = SOME 0 ∧
  t.stack_limit = lim.stack_limit ∧ c.len_size = lim.length_limit ∧ (c.be ⇔ t.be) ∧
  (lim.arch_64_bit ⇔ dimindex (:α) = 64) ∧ lim.heap_limit * w2n bytes_in_word < dimword (:α) ∧
  t.store⟨HeapLength⟩ = Word (bytes_in_word * n2w lim.heap_limit) ∧ (lim.has_fp_ops ⇔ c.has_fp_ops) ∧
  (lim.has_fp_tops ⇔ c.has_fp_tern) ∧ conf_ok (dimindex (:α)) c ∧
  init_store_ok c t.store t.memory t.mdomain t.code_buffer t.data_buffer ⇒
  state_rel c l1 l2 (initial_state ffi code co cc pe c.arch_width T lim t.stack_size t.clock) t NONE [] -/
theorem state_rel_init {α γ ffiT : Type} [Nonempty α] [Nonempty γ] [Nonempty ffiT] (t : wordSem.state α γ ffiT) (ffi : ffi_state ffiT) (c : config) (code : spt (Nat × dataLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (l1 : Nat) (l2 : Nat) (lim : limits) (pe : Nat → Nat → Prop) :
    wordSem.state.ffi t = ffi ∧
        wordSem.state.handler t = 0 ∧
          wordSem.state.gc_fun t = word_gc_fun c ∧
            code_rel c code (wordSem.state.code t) ∧
              code_oracle_rel c cc co (wordSem.state.store t) (wordSem.state.compile t) (wordSem.state.compile_oracle t)
                  (wordSem.state.code_buffer t) (wordSem.state.data_buffer t) ∧
                good_dimindex α ∧
                  lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
                    wordSem.state.stack t = [] ∧
                      wordSem.state.stack_max t = some 1 ∧
                        wordSem.state.locals_size t = some 0 ∧
                          wordSem.state.stack_limit t = limits.stack_limit lim ∧
                            data_to_word.recordtype.config.seldef.len_size c = limits.length_limit lim ∧
                              data_to_word.recordtype.config.seldef.be c = wordSem.state.be t ∧
                                limits.arch_64_bit lim = (dimindex α = 64) ∧
                                  limits.heap_limit lim * w2n (bytes_in_word : word α) < dimword α ∧
                                    FAPPLY (wordSem.state.store t) HeapLength =
                                        Word (word_mul bytes_in_word (n2w (limits.heap_limit lim))) ∧
                                      limits.has_fp_ops lim = data_to_word.recordtype.config.seldef.has_fp_ops c ∧
                                        limits.has_fp_tops lim = data_to_word.recordtype.config.seldef.has_fp_tern c ∧
                                          conf_ok (dimindex α) c ∧
                                            init_store_ok c (wordSem.state.store t) (wordSem.state.memory t)
                                              (wordSem.state.mdomain t) (wordSem.state.code_buffer t)
                                              (wordSem.state.data_buffer t) →
      state_rel c l1 l2
        (initial_state ffi code co cc pe (data_to_word.recordtype.config.seldef.arch_width c) True lim
          (wordSem.state.stack_size t) (wordSem.state.clock t))
        t none [] := by
  replayed

/- HOL4: adjust_var n ≠ 0 -/
theorem adjust_var_NOT_0 (n : Nat) : ¬adjust_var n = 0 := by
  hol4 ⟨⟩ (fs [adjust_var_def])
attribute [hol_ss] adjust_var_NOT_0

/- HOL4: state_rel c l1 l2 s t v1 locs ⇒ get_var n s.locals = SOME x ⇒ ∃w. get_var (adjust_var n) t = SOME w -/
theorem state_rel_get_var_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (v1 : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) (n : Nat) (x : v) :
    state_rel c l1 l2 s t v1 locs →
      dataSem.get_var n (dataSem.state.locals s) = some x → ∃ w, wordSem.get_var (adjust_var n) t = some w := by
  hol4 ⟨⟩ (fs [dataSem.get_var_def, wordSem.get_var_def]
  \\ fs [state_rel_def]
  \\ rpt strip_tac
  \\ hol_have (IS_SOME (lookup n s.locals)) by_ fs []
  \\ res_tac
  \\ Cases_on (lookup (adjust_var n) t.locals)
  \\ fs [])

/- HOL4: ∀n xs.
    state_rel c l1 l2 s t NONE locs ⇒
    get_vars n s.locals = SOME xs ⇒
    ∃ws. get_vars (MAP adjust_var n) t = SOME ws ∧ LENGTH xs = LENGTH ws -/
theorem state_rel_get_vars_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (n : List Nat) (xs : List v) :
    state_rel c l1 l2 s t none locs →
      dataSem.get_vars n (dataSem.state.locals s) = some xs →
        ∃ ws, wordSem.get_vars (MAP adjust_var n) t = some ws ∧ LENGTH xs = LENGTH ws := by
  hol4 ⟨n xs⟩ (Induct
  \\ fs [dataSem.get_vars_def, wordSem.get_vars_def]
  \\ rpt strip_tac
  \\ Cases_on (get_var h s.locals)
  \\ fs []
  \\ Cases_on (get_vars n s.locals)
  \\ fs []
  \\ rw_ []
  \\ imp_res_tac state_rel_get_var_IMP
  \\ fs [])

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒
  get_vars n s.locals = SOME xs ⇒
  ∃ws. get_vars (0::MAP adjust_var n) t = SOME (Loc l1 l2::ws) ∧ LENGTH xs = LENGTH ws -/
theorem state_rel_0_get_vars_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (n : List Nat) (xs : List v) :
    state_rel c l1 l2 s t none locs →
      dataSem.get_vars n (dataSem.state.locals s) = some xs →
        ∃ ws, wordSem.get_vars (0 :: MAP adjust_var n) t = some (Loc l1 l2 :: ws) ∧ LENGTH xs = LENGTH ws := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ imp_res_tac state_rel_get_vars_IMP
  \\ fs [wordSem.get_vars_def]
  \\ fs [state_rel_def, wordSem.get_var_def])

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var n s.locals = SOME x ∧ get_var (adjust_var n) t = SOME w ⇒
  2 MOD dimword (:α) ≠ 0 MOD dimword (:α) ∧ (x = Boolv T ⇒ w = Word 2w) ∧ (x = Boolv F ⇒ w = Word 0w) -/
theorem get_var_T_OR_F {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (n : Nat) (x : v) (w : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var n (dataSem.state.locals s) = some x ∧ wordSem.get_var (adjust_var n) t = some w →
      ¬2 % dimword α = 0 % dimword α ∧ (x = Boolv True → w = Word (n2w 2)) ∧ (x = Boolv False → w = Word (n2w 0)) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var n s.locals = SOME x ∧ get_var (adjust_var n) t = SOME w ⇒
  2 MOD dimword (:α) ≠ 0 MOD dimword (:α) ∧ (isBool T x ⇒ w = Word 2w) ∧ (isBool F x ⇒ w = Word 0w) -/
theorem get_var_isT_OR_isF {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (n : Nat) (x : v) (w : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var n (dataSem.state.locals s) = some x ∧ wordSem.get_var (adjust_var n) t = some w →
      ¬2 % dimword α = 0 % dimword α ∧ (isBool True x → w = Word (n2w 2)) ∧ (isBool False x → w = Word (n2w 0)) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env r s.locals = SOME x ⇒ ∃y. cut_env (adjust_sets r) t.locals = SOME y -/
theorem cut_env_IMP_cut_env {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (r : spt Unit) (x : spt v) :
    state_rel c l1 l2 s t none locs ∧ dataSem.cut_env r (dataSem.state.locals s) = some x →
      ∃ y, wordSem.cut_env (adjust_sets r) (wordSem.state.locals t) = some y := by
  replayed

/- HOL4: cut_env t l = SOME y ⇒ ∃y1 y2. cut_envs t l = SOME (y1,y2) ∧ y = union y2 y1 -/
theorem cut_env_IMP_cut_envs {α : Type} [Nonempty α] (t : spt Unit × spt Unit) (l : spt α) (y : spt α) :
    wordSem.cut_env t l = some y → ∃ y1 y2, cut_envs t l = some (y1, y2) ∧ y = union y2 y1 := by
  hol4 ⟨⟩ (gvs [wordSem.cut_env_def, AllCaseEqs]
  \\ rw_ []
  \\ gvs [])

/- HOL4: set_vars [q] [w] s = set_var q w s -/
theorem set_vars_sing {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (q : Nat) (w : word_loc α) (s : wordSem.state α β γ) :
    set_vars [q] [w] s = wordSem.set_var q w s := by
  hol4 ⟨⟩ (gvs [wordSem.set_vars_def, wordSem.set_var_def]
  \\ EVAL_TAC)

/- HOL4: jump_exc (call_env x y s) =
  jump_exc (s with stack_max := OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) y)) -/
theorem jump_exc_call_env {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x : List (word_loc α)) (y : Option Nat) (s : wordSem.state α β γ) :
    wordSem.jump_exc (wordSem.call_env x y s) =
      wordSem.jump_exc
        { s with
          stack_max :=
            OPTION_MAP2 MAX (wordSem.state.stack_max s) (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s)) y) } := by
  replayed

/- HOL4: mk_loc (jump_exc (dec_clock s)) = mk_loc (jump_exc s) -/
theorem jump_exc_dec_clock {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (s : wordSem.state β γ δ) :
    (mk_loc (wordSem.jump_exc (wordSem.dec_clock s)) : word_loc α) = mk_loc (wordSem.jump_exc s) := by
  hol4 ⟨⟩ (fs [wordSem.jump_exc_def, wordSem.dec_clock_def]
  \\ rw_ []
  \\ every_case_tac
  \\ fs [mk_loc_def])

/- HOL4: LASTN (LENGTH xs + 1) (x::xs) = x::xs -/
theorem LASTN_ADD1 {α : Type} [Nonempty α] (xs : List α) (x : α) : LASTN (LENGTH xs + 1) (x :: xs) = x :: xs := by
  replayed

/- HOL4: mk_loc (jump_exc (dec_clock s)) = mk_loc (jump_exc s) ∧ mk_loc (jump_exc (push_env y NONE s)) = mk_loc (jump_exc s) ∧
  mk_loc (jump_exc (push_env y NONE s with stack_max := m)) = mk_loc (jump_exc s) -/
theorem jump_exc_push_env_NONE {α β γ δ ε ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty ffi] (s : wordSem.state α γ ffi) (y : spt (word_loc α) × spt (word_loc α)) (m : Option Nat) :
    (mk_loc (wordSem.jump_exc (wordSem.dec_clock s)) : word_loc β) = mk_loc (wordSem.jump_exc s) ∧
      (mk_loc (wordSem.jump_exc (wordSem.push_env y none s)) : word_loc δ) = mk_loc (wordSem.jump_exc s) ∧
        (mk_loc (wordSem.jump_exc { wordSem.push_env y none s with stack_max := m }) : word_loc ε) =
          mk_loc (wordSem.jump_exc s) := by
  replayed

/- HOL4: option_le (stack_size ys) (stack_size (y::ys)) -/
theorem option_le_stack_size_cons {α : Type} [Nonempty α] (ys : List (stack_frame α)) (y : stack_frame α) :
    option_le (stack_size ys) (stack_size (y :: ys)) := by
  hol4 ⟨⟩ (fs [wordSem.stack_size_def]
  \\ qpat_abbrev_tac pat = (FOLDR _ _ _)
  \\ Cases_on pat
  \\ Cases_on (stack_size_frame y)
  \\ fs [])

/- HOL4: ∀xs ys. option_le (stack_size ys) (stack_size (xs ++ ys)) -/
theorem option_le_stack_size_append {α : Type} [Nonempty α] (xs : List (stack_frame α)) (ys : List (stack_frame α)) :
    option_le (stack_size ys) (stack_size (APPEND xs ys)) := by
  replayed

/- HOL4: IS_SOME (lookup n (union t1 t2)) ⇔ IS_SOME (lookup n t1) ∨ IS_SOME (lookup n t2) -/
theorem is_some_lookup_union {α : Type} [Nonempty α] (n : Nat) (t1 : spt α) (t2 : spt α) :
    IS_SOME (lookup n (union t1 t2)) = (IS_SOME (lookup n t1) ∨ IS_SOME (lookup n t2)) := by
  hol4 ⟨⟩ (gvs [IS_SOME_EXISTS, lookup_union, AllCaseEqs]
  \\ Cases_on (lookup n t1)
  \\ gvs [])

/- HOL4: option_le (OPTION_MAP2 $+ (stack_size (StackFrame opt ws vs x::ys)) s) t ⇒
  option_le (OPTION_MAP2 $+ (stack_size ys) opt) t -/
theorem option_le_tl {α : Type} [Nonempty α] (opt : Option Nat) (ws : List (Nat × word_loc α)) (vs : List (Nat × word_loc α)) (x : Option (Nat × Nat × Nat)) (ys : List (stack_frame α)) (s : Option Nat) (t : Option Nat) :
    option_le (OPTION_MAP2 HAdd.hAdd (stack_size (StackFrame opt ws vs x :: ys)) s) t →
      option_le (OPTION_MAP2 HAdd.hAdd (stack_size ys) opt) t := by
  replayed

/- HOL4: EVERY (λ(x1,x2). x1 = 0) ws ⇒ inter (union t (fromAList ws)) (adjust_set s) = inter t (adjust_set s) -/
theorem inter_union_lemma {α β : Type} [Nonempty α] [Nonempty β] (ws : List (Nat × α)) (t : spt α) (s : spt β) :
    EVERY (fun (x1, _) => x1 = 0) ws → inter (union t (fromAList ws)) (adjust_set s) = inter t (adjust_set s) := by
  replayed

/- HOL4: state_rel c q l s1 t1 xs locs ∧ pop_env s1 = SOME s2 ⇒
  ∃t2 l8 l9 ll. pop_env t1 = SOME t2 ∧ locs = (l8,l9)::ll ∧ state_rel c l8 l9 s2 t2 xs ll -/
theorem state_rel_pop_env_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (q : Nat) (l : Nat) (s1 : dataSem.state γ ffi) (t1 : wordSem.state α γ ffi) (xs : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) (s2 : dataSem.state γ ffi) :
    state_rel c q l s1 t1 xs locs ∧ dataSem.pop_env s1 = some s2 →
      ∃ t2 l8 l9 ll, wordSem.pop_env t1 = some t2 ∧ locs = (l8, l9) :: ll ∧ state_rel c l8 l9 s2 t2 xs ll := by
  replayed

/- HOL4: inter (insert n x (union t1 t2)) s = inter (union (insert n x t1) t2) s -/
theorem inter_insert_union {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (x : α) (t1 : spt α) (t2 : spt α) (s : spt β) :
    inter (sptree.insert n x (union t1 t2)) s = inter (union (sptree.insert n x t1) t2) s := by
  replayed

/- HOL4: state_rel c q l s1 t1 (SOME [(a,w)]) locs ∧ pop_env s1 = SOME s2 ⇒
  ∃t2 l8 l9 ll.
    pop_env t1 = SOME t2 ∧ locs = (l8,l9)::ll ∧
    state_rel c l8 l9 (set_var q1 a s2) (set_var (adjust_var q1) w t2) NONE ll -/
theorem state_rel_pop_env_set_var_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (q : Nat) (l : Nat) (s1 : dataSem.state γ ffi) (t1 : wordSem.state α γ ffi) (a : v) (w : word_loc α) (locs : List (Nat × Nat)) (s2 : dataSem.state γ ffi) (q1 : Nat) :
    state_rel c q l s1 t1 (some [(a, w)]) locs ∧ dataSem.pop_env s1 = some s2 →
      ∃ t2 l8 l9 ll,
        wordSem.pop_env t1 = some t2 ∧
          locs = (l8, l9) :: ll ∧
            state_rel c l8 l9 (dataSem.set_var q1 a s2) (wordSem.set_var (adjust_var q1) w t2) none ll := by
  replayed

/- HOL4: ∀n l. BUTLASTN n l ++ LASTN n l = l -/
theorem BUTLASTN_APPEND_LASTN {α : Type} [Nonempty α] (n : Nat) (l : List α) :
    APPEND (BUTLASTN n l) (LASTN n l) = l := by
  hol4 ⟨n l⟩ (fs [LASTN_def, BUTLASTN_def]
  \\ rewrite_tac [GSYM REVERSE_APPEND, TAKE_DROP]
  \\ fs [])

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var n s.locals = SOME x ∧ get_var (adjust_var n) t = SOME w ∧
  jump_exc s = SOME s1 ⇒
  ∃t1 d1 d2 l5 l6 ll.
    jump_exc t = SOME (t1,d1,d2) ∧ LASTN (LENGTH s1.stack + 1) locs = (l5,l6)::ll ∧
    ∀i. state_rel c l5 l6 (set_var i x s1) (set_var (adjust_var i) w t1) NONE ll -/
theorem state_rel_jump_exc {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (n : Nat) (x : v) (w : word_loc α) (s1 : dataSem.state γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var n (dataSem.state.locals s) = some x ∧
          wordSem.get_var (adjust_var n) t = some w ∧ dataSem.jump_exc s = some s1 →
      ∃ t1 d1 d2 l5 l6 ll,
        wordSem.jump_exc t = some (t1, d1, d2) ∧
          LASTN (LENGTH (dataSem.state.stack s1) + 1) locs = (l5, l6) :: ll ∧
            ∀ (i : Nat), state_rel c l5 l6 (dataSem.set_var i x s1) (wordSem.set_var (adjust_var i) w t1) none ll := by
  replayed

/- HOL4: ∀x t s. get_vars x s = SOME t ⇒ LENGTH x = LENGTH t -/
theorem get_vars_IMP_LENGTH {α : Type} [Nonempty α] (x : List Nat) (t : List α) (s : spt α) :
    dataSem.get_vars x s = some t → LENGTH x = LENGTH t := by
  hol4 ⟨x t s⟩ (Induct
  \\ fs [dataSem.get_vars_def]
  \\ rw_ []
  \\ every_case_tac
  \\ res_tac
  \\ fs []
  \\ rw_ []
  \\ fs [])

/- HOL4: ∀x t s. get_vars x s = SOME t ⇒ LENGTH x = LENGTH t -/
theorem get_vars_IMP_LENGTH_word {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x : List Nat) (t : List (word_loc α)) (s : wordSem.state α β γ) :
    wordSem.get_vars x s = some t → LENGTH x = LENGTH t := by
  hol4 ⟨x t s⟩ (Induct
  \\ fs [wordSem.get_vars_def]
  \\ rw_ []
  \\ every_case_tac
  \\ res_tac
  \\ fs []
  \\ rw_ []
  \\ fs [])

/- HOL4: lookup (adjust_var n) (fromList2 (w::ws)) = lookup n (fromList ws) -/
theorem lookup_adjust_var_fromList2 {α : Type} [Nonempty α] (n : Nat) (w : α) (ws : List α) :
    lookup (adjust_var n) (fromList2 (w :: ws)) = lookup n (fromList ws) := by
  replayed

/- HOL4: ∀xs ys. LIST_REL stack_rel xs ys ⇒ stack_size ys = size_of_stack xs -/
theorem stack_rel_IMP_size_of_stack {α : Type} [Nonempty α] (xs : List stack) (ys : List (stack_frame α)) :
    LIST_REL stack_rel xs ys → stack_size ys = size_of_stack xs := by
  replayed

/- HOL4: get_vars args s.locals = SOME q ∧ get_vars (MAP adjust_var args) t = SOME ws ∧ state_rel c l5 l6 s t NONE locs ⇒
  state_rel c l1 l2 (call_env q ss (dec_clock s)) (call_env (Loc l1 l2::ws) ss (dec_clock t)) NONE locs -/
theorem state_rel_call_env {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (args : List Nat) (s : dataSem.state γ ffi) (q : List v) (t : wordSem.state α γ ffi) (ws : List (word_loc α)) (c : config) (l5 : Nat) (l6 : Nat) (locs : List (Nat × Nat)) (l1 : Nat) (l2 : Nat) (ss : Option Nat) :
    dataSem.get_vars args (dataSem.state.locals s) = some q ∧
        wordSem.get_vars (MAP adjust_var args) t = some ws ∧ state_rel c l5 l6 s t none locs →
      state_rel c l1 l2 (dataSem.call_env q ss (dataSem.dec_clock s))
        (wordSem.call_env (Loc l1 l2 :: ws) ss (wordSem.dec_clock t)) none locs := by
  replayed

/- HOL4: get_vars (SNOC x1 x2) s = SOME x ⇒ ∃y1 y2. x = SNOC y1 y2 ∧ get_var x1 s = SOME y1 ∧ get_vars x2 s = SOME y2 -/
theorem data_get_vars_SNOC_IMP {α : Type} [Nonempty α] (x1 : Nat) (x2 : List Nat) (s : spt α) (x : List α) :
    dataSem.get_vars (SNOC x1 x2) s = some x →
      ∃ y1 y2, x = SNOC y1 y2 ∧ dataSem.get_var x1 s = some y1 ∧ dataSem.get_vars x2 s = some y2 := by
  replayed

/- HOL4: get_vars (SNOC x1 x2) s = SOME x ⇒ ∃y1 y2. x = SNOC y1 y2 ∧ get_var x1 s = SOME y1 ∧ get_vars x2 s = SOME y2 -/
theorem data_get_vars_SNOC_IMP_2 {α : Type} [Nonempty α] (x1 : Nat) (x2 : List Nat) (s : spt α) (x : List α) :
    dataSem.get_vars (SNOC x1 x2) s = some x →
      ∃ y1 y2, x = SNOC y1 y2 ∧ dataSem.get_var x1 s = some y1 ∧ dataSem.get_vars x2 s = some y2 := by
  replayed

/- HOL4: get_vars (SNOC x1 x2) s = SOME x ⇒ ∃y1 y2. x = SNOC y1 y2 ∧ get_var x1 s = SOME y1 ∧ get_vars x2 s = SOME y2 -/
theorem word_get_vars_SNOC_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x1 : Nat) (x2 : List Nat) (s : wordSem.state α β γ) (x : List (word_loc α)) :
    wordSem.get_vars (SNOC x1 x2) s = some x →
      ∃ y1 y2, x = SNOC y1 y2 ∧ wordSem.get_var x1 s = some y1 ∧ wordSem.get_vars x2 s = some y2 := by
  replayed

/- HOL4: get_vars (SNOC x1 x2) s = SOME x ⇒ ∃y1 y2. x = SNOC y1 y2 ∧ get_var x1 s = SOME y1 ∧ get_vars x2 s = SOME y2 -/
theorem word_get_vars_SNOC_IMP_2 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x1 : Nat) (x2 : List Nat) (s : wordSem.state α β γ) (x : List (word_loc α)) :
    wordSem.get_vars (SNOC x1 x2) s = some x →
      ∃ y1 y2, x = SNOC y1 y2 ∧ wordSem.get_var x1 s = some y1 ∧ wordSem.get_vars x2 s = some y2 := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ((CodePtr n,v)::xs) ⇒ v = Loc n 0 -/
theorem word_ml_inv_CodePtr {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (s : dataSem.state β γ) (n : Nat) (v : word_loc α) (xs : List (dataSem.v × word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (dataSem.state.refs s) ((dataSem.v.CodePtr n, v) :: xs) →
      v = Loc n 0 := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME x ∧ get_vars (MAP adjust_var args) t = SOME y ∧
  LAST x = CodePtr n ∧ x ≠ [] ⇒
  y ≠ [] ∧ LAST y = Loc n 0 -/
theorem state_rel_CodePtr {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (args : List Nat) (x : List v) (y : List (word_loc γ)) (n : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some x ∧
          wordSem.get_vars (MAP adjust_var args) t = some y ∧ LAST x = v.CodePtr n ∧ ¬x = [] →
      ¬y = [] ∧ LAST y = Loc n 0 := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME x ∧
  get_vars (0::MAP adjust_var args) t = SOME (Loc l1 l2::ws) ∧ find_code dest x s.code fs = SOME (q,r,ss) ⇒
  ∃args1 n1 n2.
    find_code dest (Loc l1 l2::ws) t.code fs = SOME (args1,FST (comp c n1 n2 r),ss) ∧
    state_rel c l1 l2 (call_env q ss (dec_clock s)) (call_env args1 ss (dec_clock t)) NONE locs -/
theorem find_code_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (x : List v) (ws : List (word_loc α)) (dest : Option Nat) (fs : spt Nat) (q : List v) (r : dataLang.prog) (ss : Option Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some x ∧
          wordSem.get_vars (0 :: MAP adjust_var args) t = some (Loc l1 l2 :: ws) ∧
            dataSem.find_code dest x (dataSem.state.code s) fs = some (q, r, ss) →
      ∃ args1 n1 n2,
        wordSem.find_code dest (Loc l1 l2 :: ws) (wordSem.state.code t) fs = some (args1, Prod.fst (comp c n1 n2 r), ss) ∧
          state_rel c l1 l2 (dataSem.call_env q ss (dataSem.dec_clock s))
            (wordSem.call_env args1 ss (wordSem.dec_clock t)) none locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME x ∧
  get_vars (0::MAP adjust_var args) t = SOME (Loc l1 l2::ws) ∧ find_code dest x s.code fs = SOME (q,r,ss) ⇒
  ∃args1 n1 n2.
    find_code dest (Loc l1 l2::ws) t.code fs = SOME (args1,FST (comp c n1 n2 r),ss) ∧
    state_rel c l1 l2 (call_env q ss (dec_clock s)) (call_env args1 ss (dec_clock t)) NONE locs -/
theorem find_code_thm_2 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (x : List v) (ws : List (word_loc α)) (dest : Option Nat) (fs : spt Nat) (q : List v) (r : dataLang.prog) (ss : Option Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some x ∧
          wordSem.get_vars (0 :: MAP adjust_var args) t = some (Loc l1 l2 :: ws) ∧
            dataSem.find_code dest x (dataSem.state.code s) fs = some (q, r, ss) →
      ∃ args1 n1 n2,
        wordSem.find_code dest (Loc l1 l2 :: ws) (wordSem.state.code t) fs = some (args1, Prod.fst (comp c n1 n2 r), ss) ∧
          state_rel c l1 l2 (dataSem.call_env q ss (dataSem.dec_clock s))
            (wordSem.call_env args1 ss (wordSem.dec_clock t)) none locs := by
  replayed

/- HOL4: cut_envs (adjust_sets r) t.locals = SOME y ⇒ lookup 0 (FST y) = lookup 0 t.locals -/
theorem cut_env_adjust_set_lookup_0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (r : spt Unit) (t : wordSem.state α β γ) (y : spt (word_loc α) × spt (word_loc α)) :
    cut_envs (adjust_sets r) (wordSem.state.locals t) = some y → lookup 0 (Prod.fst y) = lookup 0 (wordSem.state.locals t) := by
  replayed

/- HOL4: cut_env s r = SOME x ⇒ (IS_SOME (lookup n x) ⇔ IS_SOME (lookup n s)) -/
theorem cut_env_IMP_MEM {α : Type} [Nonempty α] (s : spt Unit) (r : spt α) (x : spt α) (n : Nat) :
    dataSem.cut_env s r = some x → IS_SOME (lookup n x) = IS_SOME (lookup n s) := by
  replayed

/- HOL4: cut_env s r = SOME x ∧ lookup n x = SOME q ⇒ lookup n r = SOME q -/
theorem cut_env_IMP_lookup {α : Type} [Nonempty α] (s : spt Unit × spt Unit) (r : spt α) (x : spt α) (n : Nat) (q : α) :
    wordSem.cut_env s r = some x ∧ lookup n x = some q → lookup n r = some q := by
  hol4 ⟨⟩ (gvs [wordSem.cut_env_def, wordSem.cut_envs_def, adjust_sets_def]
  \\ gvs [AllCaseEqs]
  \\ rw_ []
  \\ gvs [wordSem.cut_names_def]
  \\ gvs [lookup_union, lookup_inter_alt]
  \\ gvs [AllCaseEqs]
  \\ rw_ [])

/- HOL4: cut_env r y = SOME x ∧ n ∈ domain r ⇒ lookup n x = lookup n y -/
theorem cut_env_IMP_lookup_EQ {α : Type} [Nonempty α] (r : spt Unit) (y : spt α) (x : spt α) (n : Nat) :
    dataSem.cut_env r y = some x ∧ IN n (domain r) → lookup n x = lookup n y := by
  replayed

/- HOL4: cut_envs r x = SOME y ∧ IS_SOME (lookup k (SND y)) ⇒ IS_SOME (lookup k x) ∧ IS_SOME (lookup k (SND r)) -/
theorem cut_env_res_IS_SOME_IMP {α : Type} [Nonempty α] (r : spt Unit × spt Unit) (x : spt α) (y : spt α × spt α) (k : Nat) :
    cut_envs r x = some y ∧ IS_SOME (lookup k (Prod.snd y)) → IS_SOME (lookup k x) ∧ IS_SOME (lookup k (Prod.snd r)) := by
  replayed

/- HOL4: cut_envs (adjust_sets s) r = SOME x ⇒
  domain (SND x) ⊆ EVEN ∧ (IS_SOME (lookup (adjust_var n) (SND x)) ⇔ IS_SOME (lookup n s)) -/
theorem adjust_var_cut_env_IMP_MEM {α : Type} [Nonempty α] (s : spt Unit) (r : spt α) (x : spt α × spt α) (n : Nat) :
    cut_envs (adjust_sets s) r = some x →
      SUBSET (domain (Prod.snd x)) EVEN ∧ IS_SOME (lookup (adjust_var n) (Prod.snd x)) = IS_SOME (lookup n s) := by
  replayed

/- HOL4: 0 ∉ domain (adjust_set names) -/
theorem NOT_0_domain {α : Type} [Nonempty α] (names : spt α) : ¬IN 0 (domain (adjust_set names)) := by
  hol4 ⟨⟩ (fs [domain_fromAList, adjust_set_def, MEM_MAP, MEM_toAList, FORALL_PROD, adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ decide_tac)

/- HOL4: cut_envs (adjust_sets r) l = SOME y ⇒ lookup 0 (SND y) = NONE -/
theorem cut_envs_SND_nonzero {α : Type} [Nonempty α] (r : spt Unit) (l : spt α) (y : spt α × spt α) :
    cut_envs (adjust_sets r) l = some y → lookup 0 (Prod.snd y) = none := by
  hol4 ⟨⟩ (rw_ [wordSem.cut_envs_def, adjust_sets_def, AllCaseEqs]
  \\ gvs [wordSem.cut_names_def, lookup_inter_alt, NOT_0_domain])

/- HOL4: lookup (adjust_var p_1) (SND y) = SOME z1 ∧ cut_envs x l = SOME y ∧ lookup (adjust_var p_1) l = SOME z2 ⇒ z1 = z2 -/
theorem lookup_adjust_var_after_cut {α : Type} [Nonempty α] (p_1 : Nat) (y : spt α × spt α) (z1 : α) (x : spt Unit × spt Unit) (l : spt α) (z2 : α) :
    lookup (adjust_var p_1) (Prod.snd y) = some z1 ∧ cut_envs x l = some y ∧ lookup (adjust_var p_1) l = some z2 → z1 = z2 := by
  hol4 ⟨⟩ (rw_ [wordSem.cut_envs_def, adjust_sets_def, AllCaseEqs]
  \\ gvs [wordSem.cut_names_def, lookup_inter_alt])

/- HOL4: ∀opt.
    state_rel c l1 l2 s t (SOME (ZIP (xs,ws))) locs ∧ lookup 0 t.locals = SOME (Loc l1 l2) ∧ LENGTH xs = LENGTH ws ∧
    cut_env r s.locals = SOME x ∧ cut_envs (adjust_sets r) t.locals = SOME y ⇒
    state_rel c q l (call_env xs ss (push_env x (IS_SOME opt) (dec_clock s)))
      (call_env (Loc q l::ws) ss (push_env y opt (dec_clock t))) NONE ((l1,l2)::locs) -/
theorem state_rel_call_env_push_opt {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (xs : List v) (ws : List (word_loc γ)) (locs : List (Nat × Nat)) (r : spt Unit) (x : spt v) (y : spt (word_loc γ) × spt (word_loc γ)) (q : Nat) (l : Nat) (ss : Option Nat) (opt : Option (Nat × wordLang.prog × Nat × Nat)) :
    state_rel c l1 l2 s t (some (ZIP (xs, ws))) locs ∧
        lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
          LENGTH xs = LENGTH ws ∧
            dataSem.cut_env r (dataSem.state.locals s) = some x ∧
              cut_envs (adjust_sets r) (wordSem.state.locals t) = some y →
      state_rel c q l (dataSem.call_env xs ss (dataSem.push_env x (IS_SOME opt) (dataSem.dec_clock s)))
        (wordSem.call_env (Loc q l :: ws) ss (wordSem.push_env y opt (wordSem.dec_clock t))) none ((l1, l2) :: locs) := by
  replayed

/- HOL4: state_rel c l1 l2 s t (SOME (ZIP (xs,ws))) locs ∧ LENGTH xs = LENGTH ws ∧ lookup 0 t.locals = SOME (Loc l1 l2) ∧
  cut_env r s.locals = SOME x ∧ cut_envs (adjust_sets r) t.locals = SOME y ⇒
  state_rel c q l (call_env xs ss (push_env x F (dec_clock s)))
    (call_env (Loc q l::ws) ss (push_env y NONE (dec_clock t))) NONE ((l1,l2)::locs) -/
theorem state_rel_call_env_push {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (xs : List v) (ws : List (word_loc γ)) (locs : List (Nat × Nat)) (r : spt Unit) (x : spt v) (y : spt (word_loc γ) × spt (word_loc γ)) (q : Nat) (l : Nat) (ss : Option Nat) :
    state_rel c l1 l2 s t (some (ZIP (xs, ws))) locs ∧
        LENGTH xs = LENGTH ws ∧
          lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
            dataSem.cut_env r (dataSem.state.locals s) = some x ∧
              cut_envs (adjust_sets r) (wordSem.state.locals t) = some y →
      state_rel c q l (dataSem.call_env xs ss (dataSem.push_env x False (dataSem.dec_clock s)))
        (wordSem.call_env (Loc q l :: ws) ss (wordSem.push_env y none (wordSem.dec_clock t))) none ((l1, l2) :: locs) := by
  replayed

/- HOL4: ∀opt.
    state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME xs ∧ get_vars (MAP adjust_var args) t = SOME ws ∧
    cut_env r s.locals = SOME x ∧ cut_envs (adjust_sets r) t.locals = SOME y ⇒
    state_rel c q l (call_env xs ss (push_env x (IS_SOME opt) (dec_clock s)))
      (call_env (Loc q l::ws) ss (push_env y opt (dec_clock t))) NONE ((l1,l2)::locs) -/
theorem state_rel_call_env_push_env {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (xs : List v) (ws : List (word_loc α)) (r : spt Unit) (x : spt v) (y : spt (word_loc α) × spt (word_loc α)) (q : Nat) (l : Nat) (ss : Option Nat) (opt : Option (Nat × wordLang.prog × Nat × Nat)) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some xs ∧
          wordSem.get_vars (MAP adjust_var args) t = some ws ∧
            dataSem.cut_env r (dataSem.state.locals s) = some x ∧
              cut_envs (adjust_sets r) (wordSem.state.locals t) = some y →
      state_rel c q l (dataSem.call_env xs ss (dataSem.push_env x (IS_SOME opt) (dataSem.dec_clock s)))
        (wordSem.call_env (Loc q l :: ws) ss (wordSem.push_env y opt (wordSem.dec_clock t))) none ((l1, l2) :: locs) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME xs ∧ get_vars (MAP adjust_var args) t = SOME ws ∧
  find_code dest xs s.code fs = SOME (ys,prog,ss) ∧ cut_env r s.locals = SOME x ∧
  cut_envs (adjust_sets r) t.locals = SOME y ⇒
  ∃args1 n1 n2.
    find_code dest (Loc q l::ws) t.code fs = SOME (args1,FST (comp c n1 n2 prog),ss) ∧
    state_rel c q l (call_env ys ss (push_env x F (dec_clock s))) (call_env args1 ss (push_env y NONE (dec_clock t)))
      NONE ((l1,l2)::locs) -/
theorem find_code_thm_ret {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (xs : List v) (ws : List (word_loc α)) (dest : Option Nat) (fs : spt Nat) (ys : List v) (prog : dataLang.prog) (ss : Option Nat) (r : spt Unit) (x : spt v) (y : spt (word_loc α) × spt (word_loc α)) (q : Nat) (l : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some xs ∧
          wordSem.get_vars (MAP adjust_var args) t = some ws ∧
            dataSem.find_code dest xs (dataSem.state.code s) fs = some (ys, prog, ss) ∧
              dataSem.cut_env r (dataSem.state.locals s) = some x ∧
                cut_envs (adjust_sets r) (wordSem.state.locals t) = some y →
      ∃ args1 n1 n2,
        wordSem.find_code dest (Loc q l :: ws) (wordSem.state.code t) fs =
            some (args1, Prod.fst (comp c n1 n2 prog), ss) ∧
          state_rel c q l (dataSem.call_env ys ss (dataSem.push_env x False (dataSem.dec_clock s)))
            (wordSem.call_env args1 ss (wordSem.push_env y none (wordSem.dec_clock t))) none ((l1, l2) :: locs) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_vars args s.locals = SOME xs ∧ get_vars (MAP adjust_var args) t = SOME ws ∧
  find_code dest xs s.code fs = SOME (ys,prog,ss) ∧ cut_env r s.locals = SOME x ∧
  cut_envs (adjust_sets r) t.locals = SOME y ⇒
  ∃args1 n1 n2.
    find_code dest (Loc q l::ws) t.code fs = SOME (args1,FST (comp c n1 n2 prog),ss) ∧
    state_rel c q l (call_env ys ss (push_env x T (dec_clock s)))
      (call_env args1 ss (push_env y (SOME (adjust_var x0,prog1,nn,l + 1)) (dec_clock t))) NONE ((l1,l2)::locs) -/
theorem find_code_thm_handler {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (xs : List v) (ws : List (word_loc α)) (dest : Option Nat) (fs : spt Nat) (ys : List v) (prog : dataLang.prog) (ss : Option Nat) (r : spt Unit) (x : spt v) (y : spt (word_loc α) × spt (word_loc α)) (q : Nat) (l : Nat) (x0 : Nat) (prog1 : wordLang.prog) (nn : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_vars args (dataSem.state.locals s) = some xs ∧
          wordSem.get_vars (MAP adjust_var args) t = some ws ∧
            dataSem.find_code dest xs (dataSem.state.code s) fs = some (ys, prog, ss) ∧
              dataSem.cut_env r (dataSem.state.locals s) = some x ∧
                cut_envs (adjust_sets r) (wordSem.state.locals t) = some y →
      ∃ args1 n1 n2,
        wordSem.find_code dest (Loc q l :: ws) (wordSem.state.code t) fs =
            some (args1, Prod.fst (comp c n1 n2 prog), ss) ∧
          state_rel c q l (dataSem.call_env ys ss (dataSem.push_env x True (dataSem.dec_clock s)))
            (wordSem.call_env args1 ss
              (wordSem.push_env y (some (adjust_var x0, prog1, nn, l + 1)) (wordSem.dec_clock t)))
            none ((l1, l2) :: locs) := by
  replayed

/- HOL4: find_code dest xs code fs = SOME (ys,prog,ss) ⇒ ¬bad_dest_args dest xs -/
theorem data_find_code {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (dest : Option Nat) (xs : List v) (code : spt (Nat × α × γ)) (fs : spt β) (ys : List v) (prog : α) (ss : Option β) :
    dataSem.find_code dest xs code fs = some (ys, prog, ss) → ¬bad_dest_args dest xs := by
  hol4 ⟨⟩ (Cases_on dest
  \\ fs [dataSem.find_code_def, wordSem.bad_dest_args_def])

/- HOL4: ∀xs ys. s_key_eq xs ys ⇒ LENGTH xs = LENGTH ys -/
theorem s_key_eq_LENGTH {α : Type} [Nonempty α] (xs : List (stack_frame α)) (ys : List (stack_frame α)) :
    s_key_eq xs ys → LENGTH xs = LENGTH ys := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs [s_key_eq_def])

/- HOL4: ∀xs ys n. s_key_eq xs ys ⇒ s_key_eq (LASTN n xs) (LASTN n ys) -/
theorem s_key_eq_LASTN {α : Type} [Nonempty α] (xs : List (stack_frame α)) (ys : List (stack_frame α)) (n : Nat) :
    s_key_eq xs ys → s_key_eq (LASTN n xs) (LASTN n ys) := by
  replayed

/- HOL4: evaluate (q,t) = (NONE,t1) ⇒ mk_loc (jump_exc t1) = mk_loc (jump_exc t) -/
theorem evaluate_mk_loc_EQ {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (q : wordLang.prog) (t : wordSem.state α β γ) (t1 : wordSem.state α β γ) :
    wordSem.evaluate (q, t) = (none, t1) → (mk_loc (wordSem.jump_exc t1) : word_loc α) = mk_loc (wordSem.jump_exc t) := by
  replayed

/- HOL4: evaluate (c,call_env args1 ss (push_env y (SOME (x0,prog1,x1,l)) (dec_clock t))) = (SOME (Exception xx w),t1) ⇒
  mk_loc (jump_exc t1) = mk_loc (jump_exc t) -/
theorem mk_loc_eq_push_env_exc_Exception {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : wordLang.prog) (args1 : List (word_loc α)) (ss : Option Nat) (y : spt (word_loc α) × spt (word_loc α)) (x0 : Nat) (prog1 : wordLang.prog) (x1 : Nat) (l : Nat) (t : wordSem.state α β γ) (xx : word_loc α) (w : word_loc α) (t1 : wordSem.state α β γ) :
    wordSem.evaluate (c, wordSem.call_env args1 ss (wordSem.push_env y (some (x0, prog1, x1, l)) (wordSem.dec_clock t))) =
        (some (Exception xx w), t1) →
      (mk_loc (wordSem.jump_exc t1) : word_loc α) = mk_loc (wordSem.jump_exc t) := by
  replayed

/- HOL4: evaluate (c,call_env args1 ss (push_env y opt (dec_clock t))) = (SOME (Result ll w),t1) ∧ pop_env t1 = SOME t2 ⇒
  domain t2.locals = domain (FST y) ∪ domain (SND y) -/
theorem evaluate_IMP_domain_EQ {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : wordLang.prog) (args1 : List (word_loc α)) (ss : Option Nat) (y : spt (word_loc α) × spt (word_loc α)) (opt : Option (Nat × wordLang.prog × Nat × Nat)) (t : wordSem.state α β γ) (ll : word_loc α) (w : List (word_loc α)) (t1 : wordSem.state α β γ) (t2 : wordSem.state α β γ) :
    wordSem.evaluate (c, wordSem.call_env args1 ss (wordSem.push_env y opt (wordSem.dec_clock t))) =
          (some (Result ll w), t1) ∧
        wordSem.pop_env t1 = some t2 →
      domain (wordSem.state.locals t2) = UNION (domain (Prod.fst y)) (domain (Prod.snd y)) := by
  replayed

/- HOL4: evaluate (c,call_env args1 ss (push_env y (SOME (x0,prog1,x1,l)) (dec_clock t))) = (SOME (Exception ll w),t1) ⇒
  domain t1.locals = domain (FST y) ∪ domain (SND y) -/
theorem evaluate_IMP_domain_EQ_Exc {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : wordLang.prog) (args1 : List (word_loc α)) (ss : Option Nat) (y : spt (word_loc α) × spt (word_loc α)) (x0 : Nat) (prog1 : wordLang.prog) (x1 : Nat) (l : Nat) (t : wordSem.state α β γ) (ll : word_loc α) (w : word_loc α) (t1 : wordSem.state α β γ) :
    wordSem.evaluate (c, wordSem.call_env args1 ss (wordSem.push_env y (some (x0, prog1, x1, l)) (wordSem.dec_clock t))) =
        (some (Exception ll w), t1) →
      domain (wordSem.state.locals t1) = UNION (domain (Prod.fst y)) (domain (Prod.snd y)) := by
  replayed

/- HOL4: mk_loc (jump_exc (call_env args1 ss (push_env y (SOME (adjust_var n,prog1,x0,l)) (dec_clock t)))) = Loc x0 l -/
theorem mk_loc_jump_exc {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (args1 : List (word_loc β)) (ss : Option Nat) (y : spt (word_loc β) × spt (word_loc β)) (n : Nat) (prog1 : wordLang.prog) (x0 : Nat) (l : Nat) (t : wordSem.state β γ δ) :
    (mk_loc
          (wordSem.jump_exc
            (wordSem.call_env args1 ss (wordSem.push_env y (some (adjust_var n, prog1, x0, l)) (wordSem.dec_clock t)))) :
        word_loc α) =
      Loc x0 l := by
  hol4 ⟨⟩ (fs [wordSem.push_env_def, wordSem.call_env_def, wordSem.jump_exc_def]
  \\ Cases_on (env_to_list (Prod.snd y) (dec_clock t).permute)
  \\ fs [LET_DEF, LASTN_ADD1, mk_loc_def])

/- HOL4: ∀t. inc_clock 0 t = t -/
theorem inc_clock_0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state α β γ) :
    inc_clock 0 t = t := by
  hol4 ⟨t⟩ (fs [inc_clock_def, wordSem.state_component_equality])
attribute [hol_ss] inc_clock_0

/- HOL4: ∀t. inc_clock n (inc_clock m t) = inc_clock (n + m) t -/
theorem inc_clock_inc_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (m : Nat) (t : wordSem.state α β γ) :
    inc_clock n (inc_clock m t) = inc_clock (n + m) t := by
  hol4 ⟨t⟩ (fs [inc_clock_def, wordSem.state_component_equality, ADD_ASSOC])
attribute [hol_ss] inc_clock_inc_clock

/- HOL4: mk_loc (jump_exc (inc_clock ck t)) = mk_loc (jump_exc t) -/
theorem mk_loc_jmup_exc_inc_clock {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (ck : Nat) (t : wordSem.state β γ δ) :
    (mk_loc (wordSem.jump_exc (inc_clock ck t)) : word_loc α) = mk_loc (wordSem.jump_exc t) := by
  hol4 ⟨⟩ (fs [mk_loc_def, wordSem.jump_exc_def, inc_clock_def]
  \\ every_case_tac
  \\ fs [mk_loc_def])
attribute [hol_ss] mk_loc_jmup_exc_inc_clock

/- HOL4: jump_exc (inc_clock n s) = NONE ⇔ jump_exc s = NONE -/
theorem jump_exc_inc_clock_EQ_NONE {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (s : wordSem.state α β γ) :
    (wordSem.jump_exc (inc_clock n s) = none) = (wordSem.jump_exc s = none) := by
  hol4 ⟨⟩ (fs [mk_loc_def, wordSem.jump_exc_def, inc_clock_def]
  \\ every_case_tac
  \\ fs [mk_loc_def])

/- HOL4: state_rel c l1 l2 s t v1 locs ∧ s.global = SOME g ⇒ ∃x u. FLOOKUP t.store Globals = SOME (Word (get_addr c x u)) -/
theorem state_rel_lookup_globals {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (v1 : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) (g : Nat) :
    state_rel c l1 l2 s t v1 locs ∧ dataSem.state.global s = some g →
      ∃ x u, FLOOKUP (wordSem.state.store t) Globals = some (Word (get_addr c x u)) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ⇒ state_rel c l1 l2 (s with locals := x) t NONE locs -/
theorem state_rel_cut_env {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) :
    state_rel c l1 l2 s t none locs ∧ dataSem.cut_env names (dataSem.state.locals s) = some x →
      state_rel c l1 l2 { s with locals := x } t none locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t v1 locs ∧ get_var n s.locals = SOME (Block ts tag vs) ⇒
  ∃w. get_var (adjust_var n) t = SOME (Word w) -/
theorem state_rel_get_var_Block {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (v1 : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) (n : Nat) (ts : Nat) (tag : Nat) (vs : List v) :
    state_rel c l1 l2 s t v1 locs ∧ dataSem.get_var n (dataSem.state.locals s) = some (v.Block ts tag vs) →
      ∃ w, wordSem.get_var (adjust_var n) t = some (Word w) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_state_opt names_opt s = SOME x ∧ get_var v x.locals = SOME w ⇒
  ∃s'. state_rel c l1 l2 s' t NONE locs ∧ get_var v s'.locals = SOME w -/
theorem state_rel_cut_state_opt_get_var {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (v : Nat) (w : dataSem.v) :
    state_rel c l1 l2 s t none locs ∧
        cut_state_opt names_opt s = some x ∧ dataSem.get_var v (dataSem.state.locals x) = some w →
      ∃ s', state_rel c l1 l2 s' t none locs ∧ dataSem.get_var v (dataSem.state.locals s') = some w := by
  hol4 ⟨⟩ (rw_ [cut_state_opt_def]
  \\ every_case_tac
  \\ fs []
  >- metis_tac []
  \\ fs [cut_state_def]
  \\ every_case_tac
  \\ fs []
  \\ imp_res_tac state_rel_cut_env
  \\ metis_tac [])

/- HOL4: (jump_exc (dec_clock t) = NONE ⇔ jump_exc t = NONE) ∧ (jump_exc (push_env y NONE t) = NONE ⇔ jump_exc t = NONE) ∧
  (jump_exc (t with stack_max := b) = NONE ⇔ jump_exc t = NONE) -/
theorem jump_exc_push_env_NONE_simp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state α β γ) (y : spt (word_loc α) × spt (word_loc α)) (b : Option Nat) :
    (wordSem.jump_exc (wordSem.dec_clock t) = none) = (wordSem.jump_exc t = none) ∧
      (wordSem.jump_exc (wordSem.push_env y none t) = none) = (wordSem.jump_exc t = none) ∧
        (wordSem.jump_exc { t with stack_max := b } = none) = (wordSem.jump_exc t = none) := by
  replayed

/- HOL4: s_key_eq t.stack t1.stack ∧ t.handler = t1.handler ⇒ (jump_exc t1 ≠ NONE ⇔ jump_exc t ≠ NONE) -/
theorem s_key_eq_handler_eq_IMP {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (t : wordSem.state α β γ) (t1 : wordSem.state α δ ε) :
    s_key_eq (wordSem.state.stack t) (wordSem.state.stack t1) ∧ wordSem.state.handler t = wordSem.state.handler t1 →
      (¬wordSem.jump_exc t1 = none) = ¬wordSem.jump_exc t = none := by
  replayed

/- HOL4: evaluate (q,t) = (NONE,t1) ⇒ (jump_exc t1 = NONE ⇔ jump_exc t = NONE) -/
theorem eval_NONE_IMP_jump_exc_NONE_EQ {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (q : wordLang.prog) (t : wordSem.state α β γ) (t1 : wordSem.state α β γ) :
    wordSem.evaluate (q, t) = (none, t1) → (wordSem.jump_exc t1 = none) = (wordSem.jump_exc t = none) := by
  hol4 ⟨⟩ (rw_ []
  \\ with_thm wordProps.evaluate_stack_swap (qspecl_then [q, t] mp_tac)
  \\ fs []
  \\ rw_ []
  \\ imp_res_tac s_key_eq_handler_eq_IMP
  \\ metis_tac [])

/- HOL4: jump_exc (push_env y (SOME (x,prog1,l1,l2)) t) ≠ NONE -/
theorem jump_exc_push_env_SOME {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (y : spt (word_loc α) × spt (word_loc α)) (x : Nat) (prog1 : wordLang.prog) (l1 : Nat) (l2 : Nat) (t : wordSem.state α β γ) :
    ¬wordSem.jump_exc (wordSem.push_env y (some (x, prog1, l1, l2)) t) = none := by
  hol4 ⟨⟩ (fs [wordSem.jump_exc_def, wordSem.push_env_def]
  \\ Cases_on (env_to_list (Prod.snd y) t.permute)
  \\ fs [LET_DEF]
  \\ fs [LASTN_ADD1])

/- HOL4: evaluate (p,call_env ys ss (push_env x T (dec_clock s))) = (SOME (Rerr (Rraise a)),r') ⇒
  LENGTH r'.stack = LENGTH s.stack -/
theorem eval_push_env_T_Raise_IMP_stack_length {γ ffi : Type} [Nonempty γ] [Nonempty ffi] (p : dataLang.prog) (ys : List v) (ss : Option Nat) (x : spt v) (s : dataSem.state γ ffi) (a : v) (r' : dataSem.state γ ffi) :
    dataSem.evaluate (p, dataSem.call_env ys ss (dataSem.push_env x True (dataSem.dec_clock s))) =
        (some (Rerr (Rraise a)), r') →
      LENGTH (dataSem.state.stack r') = LENGTH (dataSem.state.stack s) := by
  replayed

/- HOL4: evaluate (p,call_env args1 ss (push_env y (SOME (x1,x2,x3,x4)) (dec_clock t))) = (SOME (Exception l w),t1) ⇒
  s_key_eq t1.stack t.stack ∧ t.handler = t1.handler -/
theorem eval_push_env_SOME_exc_IMP_s_key_eq {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (p : wordLang.prog) (args1 : List (word_loc α)) (ss : Option Nat) (y : spt (word_loc α) × spt (word_loc α)) (x1 : Nat) (x2 : wordLang.prog) (x3 : Nat) (x4 : Nat) (t : wordSem.state α β γ) (l : word_loc α) (w : word_loc α) (t1 : wordSem.state α β γ) :
    wordSem.evaluate (p, wordSem.call_env args1 ss (wordSem.push_env y (some (x1, x2, x3, x4)) (wordSem.dec_clock t))) =
        (some (Exception l w), t1) →
      s_key_eq (wordSem.state.stack t1) (wordSem.state.stack t) ∧ wordSem.state.handler t = wordSem.state.handler t1 := by
  replayed

/- HOL4: evaluate (c,call_env ys ss (push_env x F (dec_clock s))) = (SOME (Rerr (Rraise a)),r') ⇒
  LENGTH r'.stack < LENGTH s.stack -/
theorem eval_exc_stack_shorter {γ ffi : Type} [Nonempty γ] [Nonempty ffi] (c : dataLang.prog) (ys : List v) (ss : Option Nat) (x : spt v) (s : dataSem.state γ ffi) (a : v) (r' : dataSem.state γ ffi) :
    dataSem.evaluate (c, dataSem.call_env ys ss (dataSem.push_env x False (dataSem.dec_clock s))) =
        (some (Rerr (Rraise a)), r') →
      LENGTH (dataSem.state.stack r') < LENGTH (dataSem.state.stack s) := by
  replayed

/- HOL4: 1 ∉ domain (adjust_set names) -/
theorem NOT_1_domain {α : Type} [Nonempty α] (names : spt α) : ¬IN 1 (domain (adjust_set names)) := by
  hol4 ⟨⟩ (fs [domain_fromAList, adjust_set_def, MEM_MAP, MEM_toAList, FORALL_PROD, adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ decide_tac)

/- HOL4: 3 ∉ domain (adjust_set names) -/
theorem NOT_3_domain {α : Type} [Nonempty α] (names : spt α) : ¬IN 3 (domain (adjust_set names)) := by
  hol4 ⟨⟩ (fs [domain_fromAList, adjust_set_def, MEM_MAP, MEM_toAList, FORALL_PROD, adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ Cases_on p_1'
  \\ fs [])

/- HOL4: 5 ∉ domain (adjust_set names) -/
theorem NOT_5_domain {α : Type} [Nonempty α] (names : spt α) : ¬IN 5 (domain (adjust_set names)) := by
  hol4 ⟨⟩ (fs [domain_fromAList, adjust_set_def, MEM_MAP, MEM_toAList, FORALL_PROD, adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ Cases_on p_1'
  \\ fs []
  \\ Cases_on n
  \\ fs [])

/- HOL4: cut_names (adjust_set names) (insert 1 w l) = cut_names (adjust_set names) l -/
theorem cut_names_adjust_set_insert_1 {α β : Type} [Nonempty α] [Nonempty β] (names : spt β) (w : α) (l : spt α) :
    cut_names (adjust_set names) (sptree.insert 1 w l) = cut_names (adjust_set names) l := by
  replayed

/- HOL4: cut_names (adjust_set names) (insert 3 w l) = cut_names (adjust_set names) l -/
theorem cut_names_adjust_set_insert_3 {α β : Type} [Nonempty α] [Nonempty β] (names : spt β) (w : α) (l : spt α) :
    cut_names (adjust_set names) (sptree.insert 3 w l) = cut_names (adjust_set names) l := by
  replayed

/- HOL4: (case p of NONE => NONE | SOME x => g x) = SOME y ⇔ ∃x. p = SOME x ∧ g x = SOME y -/
theorem case_EQ_SOME_IFF {α β : Type} [Nonempty α] [Nonempty β] (p : Option β) (g : β → Option α) (y : α) :
    ((match p with
        | none => none
        | some x => g x) =
        some y) =
      ∃ x, p = some x ∧ g x = some y := by
  hol4 ⟨⟩ (Cases_on p
  \\ fs [])

/- HOL4: state_rel c l1 l2 s (set_store AllocSize (Word w) t) v locs ⇔ state_rel c l1 l2 s t v locs -/
theorem state_rel_set_store_AllocSize {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (w : word γ) (t : wordSem.state γ α β) (v : Option (List (dataSem.v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s (set_store AllocSize (Word w) t) v locs = state_rel c l1 l2 s t v locs := by
  hol4 ⟨⟩ (fs [state_rel_def, wordSem.set_store_def]
  \\ eq_tac
  \\ rw_ []
  \\ fs [heap_in_memory_store_def, FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
  \\ fs [code_oracle_rel_def, FLOOKUP_UPDATE]
  \\ metis_tac [])

/- HOL4: inter (insert n x t1) t2 = if n ∈ domain t2 then insert n x (inter t1 t2) else inter t1 t2 -/
theorem inter_insert {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (x : α) (t1 : spt α) (t2 : spt β) :
    inter (sptree.insert n x t1) t2 = if IN n (domain t2) then sptree.insert n x (inter t1 t2) else inter t1 t2 := by
  hol4 ⟨⟩ (rw_ []
  \\ fs [spt_eq_thm, wf_inter, wf_insert, lookup_inter_alt, lookup_insert]
  \\ rw_ []
  \\ fs [])

/- HOL4: lookup 0 (adjust_set l) = NONE -/
theorem lookup_0_adjust_set {α : Type} [Nonempty α] (l : spt α) : lookup 0 (adjust_set l) = none := by
  replayed

/- HOL4: lookup 1 (adjust_set l) = NONE -/
theorem lookup_1_adjust_set {α : Type} [Nonempty α] (l : spt α) : lookup 1 (adjust_set l) = none := by
  hol4 ⟨⟩ (fs [adjust_set_def, lookup_fromAList, ALOOKUP_NONE, MEM_MAP, FORALL_PROD]
  \\ fs [adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ decide_tac)

/- HOL4: lookup 3 (adjust_set l) = NONE -/
theorem lookup_3_adjust_set {α : Type} [Nonempty α] (l : spt α) : lookup 3 (adjust_set l) = none := by
  hol4 ⟨⟩ (fs [adjust_set_def, lookup_fromAList, ALOOKUP_NONE, MEM_MAP, FORALL_PROD]
  \\ fs [adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ decide_tac)

/- HOL4: lookup 5 (adjust_set l) = NONE -/
theorem lookup_5_adjust_set {α : Type} [Nonempty α] (l : spt α) : lookup 5 (adjust_set l) = none := by
  hol4 ⟨⟩ (fs [adjust_set_def, lookup_fromAList, ALOOKUP_NONE, MEM_MAP, FORALL_PROD]
  \\ fs [adjust_var_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ decide_tac)

/- HOL4: ODD n ⇒ lookup n (adjust_set l) = NONE -/
theorem lookup_ODD_adjust_set {α : Type} [Nonempty α] (n : Nat) (l : spt α) :
    ODD n → lookup n (adjust_set l) = none := by
  hol4 ⟨⟩ (fs [adjust_set_def, lookup_fromAList, ALOOKUP_NONE, MEM_MAP, FORALL_PROD]
  \\ CCONTR_TAC
  \\ fs []
  \\ rveq
  \\ fs [EVEN_adjust_var, ODD_EVEN])

/- HOL4: wf (adjust_set s) -/
theorem wf_adjust_set {α : Type} [Nonempty α] (s : spt α) : wf (adjust_set s) := by
  hol4 ⟨⟩ (fs [adjust_set_def, wf_fromAList])

/- HOL4: lookup n (adjust_set s) = if ODD n ∨ n = 0 then NONE else if (n − 2) DIV 2 ∈ domain s then SOME () else NONE -/
theorem lookup_adjust_set {α : Type} [Nonempty α] (n : Nat) (s : spt α) :
    lookup n (adjust_set s) =
      if ODD n ∨ n = 0 then none else if IN ((n - 2) / 2) (domain s) then some () else none := by
  replayed

/- HOL4: adjust_set (inter t1 t2) = inter (adjust_set t1) (adjust_set t2) -/
theorem adjust_set_inter {α β : Type} [Nonempty α] [Nonempty β] (t1 : spt α) (t2 : spt β) :
    adjust_set (inter t1 t2) = inter (adjust_set t1) (adjust_set t2) := by
  hol4 ⟨⟩ (fs [wf_adjust_set, wf_inter, spt_eq_thm, lookup_inter_alt, domain_lookup]
  \\ gvs [lookup_adjust_set]
  \\ rw_ []
  \\ gvs [])

/- HOL4: state_rel c l1 l2 s (t with locals := insert 1 x t.locals) v locs ⇔ state_rel c l1 l2 s t v locs -/
theorem state_rel_insert_1 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (x : word_loc γ) (t : wordSem.state γ α β) (v : Option (List (dataSem.v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s { t with locals := sptree.insert 1 x (wordSem.state.locals t) } v locs =
      state_rel c l1 l2 s t v locs := by
  hol4 ⟨⟩ (fs [state_rel_def]
  \\ eq_tac
  \\ rw_ []
  \\ fs [lookup_insert, adjust_var_NEQ_1]
  \\ fs [inter_insert, domain_lookup, lookup_1_adjust_set]
  \\ metis_tac [])

/- HOL4: state_rel c l1 l2 s (t with locals := insert 3 x t.locals) v locs ⇔ state_rel c l1 l2 s t v locs -/
theorem state_rel_insert_3 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (x : word_loc γ) (t : wordSem.state γ α β) (v : Option (List (dataSem.v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s { t with locals := sptree.insert 3 x (wordSem.state.locals t) } v locs =
      state_rel c l1 l2 s t v locs := by
  replayed

/- HOL4: state_rel c l1 l2 s (t with locals := insert 7 x t.locals) v locs ⇔ state_rel c l1 l2 s t v locs -/
theorem state_rel_insert_7 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (x : word_loc γ) (t : wordSem.state γ α β) (v : Option (List (dataSem.v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s { t with locals := sptree.insert 7 x (wordSem.state.locals t) } v locs =
      state_rel c l1 l2 s t v locs := by
  replayed

/- HOL4: state_rel c l1 l2 s (t with locals := insert 3 x (insert 1 y t.locals)) v locs ⇔ state_rel c l1 l2 s t v locs -/
theorem state_rel_insert_3_1 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (x : word_loc γ) (y : word_loc γ) (t : wordSem.state γ α β) (v : Option (List (dataSem.v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s { t with locals := sptree.insert 3 x (sptree.insert 1 y (wordSem.state.locals t)) } v locs =
      state_rel c l1 l2 s t v locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒
  state_rel c l1 l2 (s with clock := s.clock + 1) (t with clock := t.clock + 1) NONE locs -/
theorem state_rel_inc_clock {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t none locs →
      state_rel c l1 l2 { s with clock := dataSem.state.clock s + 1 } { t with clock := wordSem.state.clock t + 1 } none
        locs := by
  hol4 ⟨⟩ (fs [state_rel_def]
  \\ fs []
  \\ metis_tac [])

/- HOL4: dec_clock (s with clock := s.clock + 1) = s ∧ dec_clock (t with clock := t.clock + 1) = t -/
theorem dec_clock_inc_clock {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (s : dataSem.state α β) (t : wordSem.state γ δ ε) :
    dataSem.dec_clock { s with clock := dataSem.state.clock s + 1 } = s ∧
      wordSem.dec_clock { t with clock := wordSem.state.clock t + 1 } = t := by
  hol4 ⟨⟩ (fs [dataSem.dec_clock_def, wordSem.dec_clock_def]
  \\ fs [dataSem.state_component_equality]
  \\ fs [wordSem.state_component_equality])

/- HOL4: word_gc_move c' (Word c,i,pa,old,m,dm) = (w1,i1,pa1,m1,c1) ⇒ isWord w1 -/
theorem word_gc_move_IMP_isWord {α : Type} [Nonempty α] (c' : config) (c : word α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    word_gc_move c' (Word c, i, pa, old, m, dm) = (w1, i1, pa1, m1, c1) → isWord w1 := by
  replayed

/- HOL4: word_gen_gc_move c' (Word c,i,pa,ib,pb,old,m,dm) = (w1,i1,pa1,ib1,pb1,m1,c1) ⇒ isWord w1 -/
theorem word_gen_gc_move_IMP_isWord {α : Type} [Nonempty α] (c' : config) (c : word α) (i : word α) (pa : word α) (ib : word α) (pb : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    word_gen_gc_move c' (Word c, i, pa, ib, pb, old, m, dm) = (w1, i1, pa1, ib1, pb1, m1, c1) → isWord w1 := by
  replayed

/- HOL4: word_gen_gc_partial_move c' (Word c,i,pa,old,m,dm,gs,rs) = (w1,i1,pa1,m1,c1) ⇒ isWord w1 -/
theorem word_gen_gc_partial_move_IMP_isWord {α : Type} [Nonempty α] (c' : config) (c : word α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    word_gen_gc_partial_move c' (Word c, i, pa, old, m, dm, gs, rs) = (w1, i1, pa1, m1, c1) → isWord w1 := by
  replayed

/- HOL4: loc_ok (word_addr c w) -/
theorem loc_ok_word_addr {α : Type} [Nonempty α] (c : config) (w : heap_address (word_loc α)) :
    loc_ok (word_addr c w) := by
  replayed

/- HOL4: ∀ws i pa old m dm ws2 i2 pa2 m2 c2 c.
    word_gc_move_roots c (ws,i,pa,old,m,dm) = (ws2,i2,pa2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gc_move_roots c (FILTER isWord ws,i,pa,old,m,dm) = (FILTER isWord ws2,i2,pa2,m2,c2) -/
theorem word_gc_move_roots_IMP_FILTER0 {α : Type} [Nonempty α] (ws : List (word_loc α)) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gc_move_roots c (ws, i, pa, old, m, dm) = (ws2, i2, pa2, m2, c2) ∧ EVERY loc_ok ws →
      word_gc_move_roots c (FILTER isWord ws, i, pa, old, m, dm) = (FILTER isWord ws2, i2, pa2, m2, c2) := by
  replayed

/- HOL4: ∀ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
    word_gen_gc_move_roots c (ws,i,pa,ib,pb,old,m,dm) = (ws2,i2,pa2,ib2,pb2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gen_gc_move_roots c (FILTER isWord ws,i,pa,ib,pb,old,m,dm) = (FILTER isWord ws2,i2,pa2,ib2,pb2,m2,c2) -/
theorem word_gen_gc_move_roots_IMP_FILTER0 {α : Type} [Nonempty α] (ws : List (word_loc α)) (i : word α) (pa : word α) (ib : word α) (pb : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (ib2 : word α) (pb2 : word α) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gen_gc_move_roots c (ws, i, pa, ib, pb, old, m, dm) = (ws2, i2, pa2, ib2, pb2, m2, c2) ∧ EVERY loc_ok ws →
      word_gen_gc_move_roots c (FILTER isWord ws, i, pa, ib, pb, old, m, dm) =
        (FILTER isWord ws2, i2, pa2, ib2, pb2, m2, c2) := by
  replayed

/- HOL4: ∀ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
    word_gen_gc_partial_move_roots c (ws,i,pa,old,m,dm,gs,rs) = (ws2,i2,pa2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gen_gc_partial_move_roots c (FILTER isWord ws,i,pa,old,m,dm,gs,rs) = (FILTER isWord ws2,i2,pa2,m2,c2) -/
theorem word_gen_gc_partial_move_roots_IMP_FILTER {ε δ γ β α : Type} (gs : word α) (rs : word α) (ws : List (word_loc α)) (i : word α) (pa : word α) (ib : β) (pb : γ) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (ib2 : δ) (pb2 : ε) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gen_gc_partial_move_roots c (ws, i, pa, old, m, dm, gs, rs) = (ws2, i2, pa2, m2, c2) ∧ EVERY loc_ok ws →
      word_gen_gc_partial_move_roots c (FILTER isWord ws, i, pa, old, m, dm, gs, rs) =
        (FILTER isWord ws2, i2, pa2, m2, c2) := by
  rintro ⟨h, ok⟩
  have filtered :
      word_gen_gc_partial_move_roots.go c old dm gs rs (FILTER isWord ws) i pa m =
        (FILTER isWord (word_gen_gc_partial_move_roots.go c old dm gs rs ws i pa m).1,
          (word_gen_gc_partial_move_roots.go c old dm gs rs ws i pa m).2) := by
    clear h
    induction ws generalizing i pa m with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | Loc a b =>
        simp only [EVERY, loc_ok] at ok
        simp [FILTER, isWord, word_gen_gc_partial_move_roots.go, word_gen_gc_partial_move, ok.1, ih (ok := ok.2)]
      | Word w =>
        simp [FILTER, isWord, word_gen_gc_partial_move_roots.go, ih (ok := ok.2)]
        exact (Aux.M12PartG.partial_move_root_relation c (.Word w) i pa old m dm gs rs).1.mp trivial
  simp only [word_gen_gc_partial_move_roots] at h ⊢
  rw [filtered, h]

/- HOL4: word_gc_fun c (xs,m,dm,s) = SOME (stack1,m1,s1) ∧ EVERY loc_ok xs ⇒
  word_gc_fun c (FILTER isWord xs,m,dm,s) = SOME (FILTER isWord stack1,m1,s1) -/
theorem word_gc_fun_IMP_FILTER {α : Type} [Nonempty α] (c : config) (xs : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) (stack1 : List (word_loc α)) (m1 : word α → word_loc α) (s1 : fmap store_name (word_loc α)) :
    word_gc_fun c (xs, m, dm, s) = some (stack1, m1, s1) ∧ EVERY loc_ok xs →
      word_gc_fun c (FILTER isWord xs, m, dm, s) = some (FILTER isWord stack1, m1, s1) := by
  replayed

/- HOL4: ∀xs ys. LENGTH (loc_merge xs ys) = LENGTH xs -/
theorem LENGTH_loc_merge {α : Type} [Nonempty α] (xs : List (word_loc α)) (ys : List (word_loc α)) :
    LENGTH (loc_merge xs ys) = LENGTH xs := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs [loc_merge_def]
  \\ Cases_on h
  \\ fs [loc_merge_def]
  \\ Cases_on h'
  \\ fs [loc_merge_def])

/- HOL4: ∀ws i pa old m dm ws2 i2 pa2 m2 c2 c.
    word_gc_move_roots c (FILTER isWord ws,i,pa,old,m,dm) = (ws2,i2,pa2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gc_move_roots c (ws,i,pa,old,m,dm) = (loc_merge ws ws2,i2,pa2,m2,c2) -/
theorem word_gc_move_roots_IMP_FILTER {α : Type} [Nonempty α] (ws : List (word_loc α)) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gc_move_roots c (FILTER isWord ws, i, pa, old, m, dm) = (ws2, i2, pa2, m2, c2) ∧ EVERY loc_ok ws →
      word_gc_move_roots c (ws, i, pa, old, m, dm) = (loc_merge ws ws2, i2, pa2, m2, c2) := by
  replayed

/- HOL4: ∀ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
    word_gen_gc_move_roots c (FILTER isWord ws,i,pa,ib,pb,old,m,dm) = (ws2,i2,pa2,ib2,pb2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gen_gc_move_roots c (ws,i,pa,ib,pb,old,m,dm) = (loc_merge ws ws2,i2,pa2,ib2,pb2,m2,c2) -/
theorem word_gen_gc_move_roots_IMP_FILTER {α : Type} [Nonempty α] (ws : List (word_loc α)) (i : word α) (pa : word α) (ib : word α) (pb : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (ib2 : word α) (pb2 : word α) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gen_gc_move_roots c (FILTER isWord ws, i, pa, ib, pb, old, m, dm) = (ws2, i2, pa2, ib2, pb2, m2, c2) ∧
        EVERY loc_ok ws →
      word_gen_gc_move_roots c (ws, i, pa, ib, pb, old, m, dm) = (loc_merge ws ws2, i2, pa2, ib2, pb2, m2, c2) := by
  replayed

/- HOL4: ∀ws i pa old m dm gs rs ws2 i2 pa2 m2 c2 c.
    word_gen_gc_partial_move_roots c (FILTER isWord ws,i,pa,old,m,dm,gs,rs) = (ws2,i2,pa2,m2,c2) ∧ EVERY loc_ok ws ⇒
    word_gen_gc_partial_move_roots c (ws,i,pa,old,m,dm,gs,rs) = (loc_merge ws ws2,i2,pa2,m2,c2) -/
theorem word_gen_gc_partial_move_roots_IMP_FILTER_2 {α : Type} [Nonempty α] (ws : List (word_loc α)) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (ws2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c2 : Prop) (c : config) :
    word_gen_gc_partial_move_roots c (FILTER isWord ws, i, pa, old, m, dm, gs, rs) = (ws2, i2, pa2, m2, c2) ∧
        EVERY loc_ok ws →
      word_gen_gc_partial_move_roots c (ws, i, pa, old, m, dm, gs, rs) = (loc_merge ws ws2, i2, pa2, m2, c2) := by
  replayed

/- HOL4: ∀xs. loc_merge xs (FILTER isWord xs) = xs -/
theorem loc_merge_FILTER_isWord {α : Type} [Nonempty α] (xs : List (word_loc α)) :
    loc_merge xs (FILTER isWord xs) = xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [loc_merge_def]
  \\ Cases
  \\ fs [loc_merge_def, wordSem.isWord_def])

/- HOL4: word_gc_fun c (FILTER isWord xs,m,dm,s) = SOME (ys,m1,s1) ∧ EVERY loc_ok xs ⇒
  word_gc_fun c (xs,m,dm,s) = SOME (loc_merge xs ys,m1,s1) -/
theorem word_gc_fun_loc_merge {α : Type} [Nonempty α] (c : config) (xs : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) (ys : List (word_loc α)) (m1 : word α → word_loc α) (s1 : fmap store_name (word_loc α)) :
    word_gc_fun c (FILTER isWord xs, m, dm, s) = some (ys, m1, s1) ∧ EVERY loc_ok xs →
      word_gc_fun c (xs, m, dm, s) = some (loc_merge xs ys, m1, s1) := by
  replayed

/- HOL4: gc_fun_const_ok (word_gc_fun c) -/
theorem gc_fun_const_ok_word_gc_fun {α : Type} [Nonempty α] (c : config) :
    gc_fun_const_ok (word_gc_fun c : wordSem.gc_fun_type α) := by
  hol4 ⟨⟩ (fs [word_simpProof.gc_fun_const_ok_def]
  \\ rw_ []
  \\ PairCases_on x
  \\ fs []
  \\ PairCases_on y
  \\ fs []
  \\ imp_res_tac word_gc_IMP_EVERY2
  \\ pop_mp
  \\ match_mp_tac LIST_REL_mono
  \\ fs [])

/- HOL4: word_gc_fun c (xs ++ ys,m,dm,s) = SOME (zs,m1,s1) ⇒
  ∃zs1 zs2. zs = zs1 ++ zs2 ∧ LENGTH xs = LENGTH zs1 ∧ LENGTH ys = LENGTH zs2 -/
theorem word_gc_fun_APPEND_IMP {α : Type} [Nonempty α] (c : config) (xs : List (word_loc α)) (ys : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) (zs : List (word_loc α)) (m1 : word α → word_loc α) (s1 : fmap store_name (word_loc α)) :
    word_gc_fun c (APPEND xs ys, m, dm, s) = some (zs, m1, s1) →
      ∃ zs1 zs2, zs = APPEND zs1 zs2 ∧ LENGTH xs = LENGTH zs1 ∧ LENGTH ys = LENGTH zs2 := by
  replayed

/- HOL4: LENGTH (FILTER isWord ts) = LENGTH qs ⇒ loc_merge (ts ++ xs) (qs ++ ys) = loc_merge ts qs ++ loc_merge xs ys -/
theorem IMP_loc_merge_APPEND {α : Type} [Nonempty α] (ts : List (word_loc α)) (qs : List (word_loc α)) (xs : List (word_loc α)) (ys : List (word_loc α)) :
    LENGTH (FILTER isWord ts) = LENGTH qs →
      loc_merge (APPEND ts xs) (APPEND qs ys) = APPEND (loc_merge ts qs) (loc_merge xs ys) := by
  replayed

/- HOL4: TAKE (LENGTH q) (loc_merge (MAP SND q) xs ++ ys) = loc_merge (MAP SND q) xs ∧
  DROP (LENGTH q) (loc_merge (MAP SND q) xs ++ ys) = ys -/
theorem TAKE_DROP_loc_merge_APPEND {α β : Type} [Nonempty α] [Nonempty β] (q : List (β × word_loc α)) (xs : List (word_loc α)) (ys : List (word_loc α)) :
    TAKE (LENGTH q) (APPEND (loc_merge (MAP Prod.snd q) xs) ys) = loc_merge (MAP Prod.snd q) xs ∧
      DROP (LENGTH q) (APPEND (loc_merge (MAP Prod.snd q) xs) ys) = ys := by
  hol4 ⟨⟩ (hol_have (LENGTH q = LENGTH (loc_merge (MAP Prod.snd q) xs)) by_ fs [LENGTH_loc_merge]
  \\ fs [TAKE_LENGTH_APPEND, DROP_LENGTH_APPEND])

/- HOL4: ∀xs. loc_merge xs [] = xs -/
theorem loc_merge_NIL {α : Type} [Nonempty α] (xs : List (word_loc α)) : loc_merge xs [] = xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [loc_merge_def]
  \\ Cases
  \\ fs [loc_merge_def])

/- HOL4: ∀xs1 xs2 ys. ∃zs1 zs2.
    loc_merge (xs1 ++ xs2) ys = zs1 ++ zs2 ∧ LENGTH zs1 = LENGTH xs1 ∧ LENGTH xs2 = LENGTH xs2 ∧
    ∃ts. loc_merge xs2 ts = zs2 -/
theorem loc_merge_APPEND {α : Type} [Nonempty α] (xs1 : List (word_loc α)) (xs2 : List (word_loc α)) (ys : List (word_loc α)) :
    ∃ zs1 zs2,
      loc_merge (APPEND xs1 xs2) ys = APPEND zs1 zs2 ∧
        LENGTH zs1 = LENGTH xs1 ∧ LENGTH xs2 = LENGTH xs2 ∧ ∃ ts, loc_merge xs2 ts = zs2 := by
  replayed

/- HOL4: ∀xs ys. LIST_REL (λx y. (isWord y ⇒ isWord x) ∧ (¬isWord x ⇒ x = y)) xs (loc_merge xs ys) -/
theorem EVERY2_loc_merge {α : Type} [Nonempty α] (xs : List (word_loc α)) (ys : List (word_loc α)) :
    LIST_REL (fun x y => (isWord y → isWord x) ∧ (¬isWord x → x = y)) xs (loc_merge xs ys) := by
  replayed

/- HOL4: ∀xs ys. ∃ss. dec_stack (loc_merge (enc_stack xs) ys) xs = SOME ss -/
theorem dec_stack_loc_merge_enc_stack {α : Type} [Nonempty α] (xs : List (stack_frame α)) (ys : List (word_loc α)) :
    ∃ ss, dec_stack (loc_merge (enc_stack xs) ys) xs = some ss := by
  hol4 ⟨xs ys⟩ (Induct
  \\ fs [wordSem.enc_stack_def, loc_merge_def, wordSem.dec_stack_def]
  \\ Cases
  \\ (rename1 (StackFrame _ _ _ opt))
  \\ Cases_on opt
  \\ gvs []
  \\ TRY (PairCases_on x)
  \\ fs [wordSem.enc_stack_def]
  \\ rw_ []
  \\ with_thm loc_merge_APPEND (qspecl_then [MAP Prod.snd l0, enc_stack xs, ys] mp_tac)
  \\ rw_ []
  \\ fs []
  \\ fs [wordSem.dec_stack_def]
  \\ pop_assum (gsym (fs_with []))
  \\ fs [DROP_LENGTH_APPEND]
  \\ first_x_assum (qspecl_then [ts] assume_tac)
  \\ fs []
  \\ decide_tac)

/- HOL4: ∀l zs1.
    ALOOKUP l 0 = SOME (Loc q r) ∧ LIST_REL (λx y. (isWord y ⇒ isWord x) ∧ (¬isWord x ⇒ x = y)) (MAP SND l) zs1 ⇒
    ALOOKUP (ZIP (MAP FST l,zs1)) 0 = SOME (Loc q r) -/
theorem ALOOKUP_ZIP {α : Type} [Nonempty α] (q : Nat) (r : Nat) (l : List (Nat × word_loc α)) (zs1 : List (word_loc α)) :
    ALOOKUP l 0 = some (Loc q r) ∧
        LIST_REL (fun x y => (isWord y → isWord x) ∧ (¬isWord x → x = y)) (MAP Prod.snd l) zs1 →
      ALOOKUP (ZIP (MAP Prod.fst l, zs1)) 0 = some (Loc q r) := by
  replayed

/- HOL4: ∀xs ys ts stack locs.
    LIST_REL stack_rel ts xs ∧ LIST_REL contains_loc xs locs ∧ dec_stack (loc_merge (enc_stack xs) ys) xs = SOME stack ⇒
    LIST_REL stack_rel ts stack ∧ LIST_REL contains_loc stack locs -/
theorem stack_rel_dec_stack_IMP_stack_rel {α : Type} [Nonempty α] (xs : List (stack_frame α)) (ys : List (word_loc α)) (ts : List stack) (stack : List (stack_frame α)) (locs : List (Nat × Nat)) :
    LIST_REL stack_rel ts xs ∧ LIST_REL contains_loc xs locs ∧ dec_stack (loc_merge (enc_stack xs) ys) xs = some stack →
      LIST_REL stack_rel ts stack ∧ LIST_REL contains_loc stack locs := by
  replayed

/- HOL4: join_env s [] = [] -/
theorem join_env_NIL {α β : Type} [Nonempty α] [Nonempty β] (s : spt α) :
    (join_env s [] : List (α × β)) = [] := by
  hol4 ⟨⟩ (fs [join_env_def])

/- HOL4: join_env s ((n,v)::xs) = if n ≠ 0 ∧ EVEN n then (THE (lookup ((n − 2) DIV 2) s),v)::join_env s xs else join_env s xs -/
theorem join_env_CONS {α β : Type} [Nonempty α] [Nonempty β] (s : spt α) (n : Nat) (v : β) (xs : List (Nat × β)) :
    join_env s ((n, v) :: xs) =
      if ¬n = 0 ∧ EVEN n then (THE (lookup ((n - 2) / 2) s), v) :: join_env s xs else join_env s xs := by
  hol4 ⟨⟩ (fs [join_env_def]
  \\ rw_ [])

/- HOL4: ∀xs ys. LIST_REL stack_rel xs ys ⇒ FILTER isWord (MAP SND (flat xs ys)) = FILTER isWord (enc_stack ys) -/
theorem FILTER_enc_stack_lemma {α : Type} [Nonempty α] (xs : List stack) (ys : List (stack_frame α)) :
    LIST_REL stack_rel xs ys → FILTER isWord (MAP Prod.snd (flat xs ys)) = FILTER isWord (enc_stack ys) := by
  replayed

/- HOL4: (stack_rel (Env i s) y ⇔ ∃rets vs. stack_rel (Env i s) y ∧ y = StackFrame i rets vs NONE) ∧
  (stack_rel (Exc i s n) y ⇔ ∃rets vs x1 x2 x3. stack_rel (Exc i s n) y ∧ y = StackFrame i rets vs (SOME (x1,x2,x3))) -/
theorem stack_rel_simp {α : Type} [Nonempty α] (i : Option Nat) (s : spt v) (y : stack_frame α) (n : Nat) :
    (stack_rel (stack.Env i s) y = ∃ rets vs, stack_rel (stack.Env i s) y ∧ y = StackFrame i rets vs none) ∧
      stack_rel (stack.Exc i s n) y =
        ∃ rets vs x1 x2 x3, stack_rel (stack.Exc i s n) y ∧ y = StackFrame i rets vs (some (x1, x2, x3)) := by
  replayed

/- HOL4: ∀vs s zs1.
    EVERY (λ(x1,x2). x1 ≠ 0 ∧ EVEN x1) vs ∧ LENGTH (join_env s vs) = LENGTH zs1 ∧
    LIST_REL (λx y. (isWord x ⇔ isWord y) ∧ (¬isWord x ⇒ x = y)) (MAP SND (join_env s vs)) zs1 ⇒
    join_env s (ZIP (MAP FST vs,loc_merge (MAP SND vs) (FILTER isWord zs1))) = ZIP (MAP FST (join_env s vs),zs1) -/
theorem join_env_EQ_ZIP {α β : Type} [Nonempty α] [Nonempty β] (vs : List (Nat × word_loc α)) (s : spt β) (zs1 : List (word_loc α)) :
    EVERY (fun (x1, _) => ¬x1 = 0 ∧ EVEN x1) vs ∧
        LENGTH (join_env s vs) = LENGTH zs1 ∧
          LIST_REL (fun x y => isWord x = isWord y ∧ (¬isWord x → x = y)) (MAP Prod.snd (join_env s vs)) zs1 →
      join_env s (ZIP (MAP Prod.fst vs, loc_merge (MAP Prod.snd vs) (FILTER isWord zs1))) =
        ZIP (MAP Prod.fst (join_env s vs), zs1) := by
  replayed

/- HOL4: ∀vs zs1 s.
    LIST_REL (λx y. (isWord x ⇔ isWord y) ∧ (¬isWord x ⇒ x = y)) (MAP SND (join_env s vs)) zs1 ∧
    EVERY (λ(x1,x2). x1 ≠ 0 ∧ EVEN x1) vs ∧ LENGTH (join_env s vs) = LENGTH zs1 ⇒
    LENGTH (FILTER isWord (MAP SND vs)) = LENGTH (FILTER isWord zs1) -/
theorem LENGTH_MAP_SND_join_env_IMP {α β : Type} [Nonempty α] [Nonempty β] (vs : List (Nat × word_loc α)) (zs1 : List (word_loc α)) (s : spt β) :
    LIST_REL (fun x y => isWord x = isWord y ∧ (¬isWord x → x = y)) (MAP Prod.snd (join_env s vs)) zs1 ∧
        EVERY (fun (x1, _) => ¬x1 = 0 ∧ EVEN x1) vs ∧ LENGTH (join_env s vs) = LENGTH zs1 →
      LENGTH (FILTER isWord (MAP Prod.snd vs)) = LENGTH (FILTER isWord zs1) := by
  replayed

/- HOL4: y1 = y2 ∧ x1 = x2 ⇒ f x1 y1 = f x2 y2 -/
theorem lemma1 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (y1 : α) (y2 : α) (x1 : β) (x2 : β) (f : β → α → γ) :
    y1 = y2 ∧ x1 = x2 → f x1 y1 = f x2 y2 := by
  hol4 ⟨⟩ (fs [])

/- HOL4: LIST_REL stack_rel xs stack ∧
  LIST_REL (λx y. (isWord x ⇔ isWord y) ∧ (¬isWord x ⇒ x = y)) (MAP SND (flat xs ys)) stack1 ∧
  dec_stack (loc_merge (enc_stack ys) (FILTER isWord stack1)) ys = SOME stack ∧ LIST_REL stack_rel xs ys ⇒
  flat xs stack = ZIP (MAP FST (flat xs ys),stack1) -/
theorem word_gc_fun_EL_lemma {α : Type} [Nonempty α] (xs : List stack) (stack : List (stack_frame α)) (ys : List (stack_frame α)) (stack1 : List (word_loc α)) :
    LIST_REL stack_rel xs stack ∧
        LIST_REL (fun x y => isWord x = isWord y ∧ (¬isWord x → x = y)) (MAP Prod.snd (flat xs ys)) stack1 ∧
          dec_stack (loc_merge (enc_stack ys) (FILTER isWord stack1)) ys = some stack ∧ LIST_REL stack_rel xs ys →
      flat xs stack = ZIP (MAP Prod.fst (flat xs ys), stack1) := by
  replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (x::xs) ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (xs ++ [x]) -/
theorem word_ml_inv_cons_snoc {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (x : v × word_loc α) (xs : List (v × word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs (x :: xs) →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs (APPEND xs [x]) := by
  hol4 ⟨⟩ (match_mp_tac word_ml_inv_rearrange
  \\ fs []
  \\ rw_ []
  \\ fs [])

/- HOL4: size_of lims (x::xs) refs seen =
  (let
     (n1,refs1,seen1) = size_of lims xs refs seen;
     (n2,refs2,seen2) = size_of lims [x] refs1 seen1
   in
     (n1 + n2,refs2,seen2)) -/
theorem size_of_cons (lims : limits) (x : v) (xs : List v) (refs : spt (ref v)) (seen : spt Unit) :
    size_of lims (x :: xs) refs seen =
      let (n1, (refs1, seen1)) := size_of lims xs refs seen;
      let (n2, (refs2, seen2)) := size_of lims [x] refs1 seen1;
      (n1 + n2, refs2, seen2) := by
  replayed

/- HOL4: ∀xs. size_of lims (xs ++ global_to_vs x) refs seen = size_of lims (xs ++ [the_global x]) refs seen -/
theorem size_of_global_to_vs (lims : limits) (x : Option Nat) (refs : spt (ref v)) (seen : spt Unit) (xs : List v) :
    size_of lims (APPEND xs (global_to_vs x)) refs seen = size_of lims (APPEND xs [the_global x]) refs seen := by
  replayed

/- HOL4: toListA a (mk_BN t1 t2) = toListA a (BN t1 t2) ∧ toListA a (mk_BS t1 x t2) = toListA a (BS t1 x t2) -/
theorem toListA_mk {α : Type} [Nonempty α] (a : List α) (t1 : spt α) (t2 : spt α) (x : α) :
    toListA a (mk_BN t1 t2) = toListA a (BN t1 t2) ∧ toListA a (mk_BS t1 x t2) = toListA a (BS t1 x t2) := by
  hol4 ⟨⟩ (Cases_on t1
  \\ Cases_on t2
  \\ rw_ [mk_BS_def, mk_BN_def]
  \\ fs [toListA_def])

/- HOL4: ∀k s x. lookup k s = SOME x ⇒ PERM (toList s) (x::toList (delete k s)) -/
theorem PERM_toList_delete {α : Type} [Nonempty α] (k : Nat) (s : spt α) (x : α) :
    lookup k s = some x → PERM (toList s) (x :: toList (delete k s)) := by
  replayed

/- HOL4: ∀l s.
    (∀n. IS_SOME (lookup n s) ⇔ IS_SOME (ALOOKUP l (adjust_var n))) ∧ ALL_DISTINCT (MAP FST l) ⇒
    PERM (MAP FST (MAP (λ(n,v). (THE (lookup ((n − 2) DIV 2) s),v)) (FILTER (λ(n,v). n ≠ 0 ∧ EVEN n) l))) (toList s) -/
theorem PERM_lookup_toList_lemma {α β : Type} [Nonempty α] [Nonempty β] (l : List (Nat × α)) (s : spt β) :
    (∀ (n : Nat), IS_SOME (lookup n s) = IS_SOME (ALOOKUP l (adjust_var n))) ∧ ALL_DISTINCT (MAP Prod.fst l) →
      PERM
        (MAP Prod.fst (MAP (fun (n, v) => (THE (lookup ((n - 2) / 2) s), v)) (FILTER (fun (n, _) => ¬n = 0 ∧ EVEN n) l)))
        (toList s) := by
  replayed

/- HOL4: ∀xs ys. LIST_REL stack_rel xs ys ⇒ PERM (MAP FST (flat xs ys)) (FLAT (MAP extract_stack xs)) -/
theorem flat_PERM_extract_stack {α : Type} [Nonempty α] (xs : List stack) (ys : List (stack_frame α)) :
    LIST_REL stack_rel xs ys → PERM (MAP Prod.fst (flat xs ys)) (FLAT (MAP extract_stack xs)) := by
  replayed

/- HOL4: ∀heap. ALL_DISTINCT (data_pointers heap) -/
theorem ALL_DISTINCT_data_pointers {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) :
    ALL_DISTINCT (data_pointers heap) := by
  replayed

/- HOL4: ∀p1 p2. set p1 ⊆ set p2 ∧ ALL_DISTINCT p1 ⇒ SUM (MAP (lookup_len heap) p1) ≤ SUM (MAP (lookup_len heap) p2) -/
theorem SUM_MAP_lookup_len_LESS_EQ {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (p1 : List Nat) (p2 : List Nat) :
    SUBSET (LIST_TO_SET p1) (LIST_TO_SET p2) ∧ ALL_DISTINCT p1 →
      SUM (MAP (lookup_len heap) p1) ≤ SUM (MAP (lookup_len heap) p2) := by
  replayed

/- HOL4: set (data_pointers heap) = {a | isSomeDataElement (heap_lookup a heap)} -/
theorem set_data_pointers {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) :
    LIST_TO_SET (data_pointers heap) = GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap)) := by
  replayed

/- HOL4: size_of lims [Block ts tag vs] refs seen =
  if vs = [] then (if is_exn_tag tag then 1 else 0,refs,seen)
  else if IS_SOME (lookup ts seen) then (0,refs,seen)
  else (let (n,refs',seen') = size_of lims vs refs (insert ts () seen) in (n + LENGTH vs + 1,refs',seen')) -/
theorem size_of_Block (lims : limits) (ts : Nat) (tag : Nat) (vs : List v) (refs : spt (ref v)) (seen : spt Unit) :
    size_of lims [v.Block ts tag vs] refs seen =
      if vs = [] then (if is_exn_tag tag then 1 else 0, refs, seen)
      else
        if IS_SOME (lookup ts seen) then (0, refs, seen)
        else
          let (n, (refs', seen')) := size_of lims vs refs (sptree.insert ts () seen);
          (n + LENGTH vs + 1, refs', seen') := by
  hol4 ⟨⟩ (Cases_on vs
  \\ fs [size_of_def])

/- HOL4: ∀n m. good_dimindex (:α) ∧ n ≤ m ⇒ LENGTH (n2mw n) ≤ bignum_digits (dimindex (:α) = 64) m -/
theorem LENGTH_n2mw_LE_bignum_digits {α : Type} [Nonempty α] (n : Nat) (m : Nat) :
    good_dimindex α ∧ n ≤ m → LENGTH (n2mw n : List (word α)) ≤ bignum_digits (dimindex α = 64) m := by
  replayed

/- HOL4: ∀lims roots r1 s1 root_vars vars n2 r2 s2 p1 refs.
    (∀n. reachable_refs root_vars refs n ∧ n ∈ FDOM f ⇒ bc_ref_inv c n refs (f,tf,heap,be)) ∧ no_thunks_in_refs refs ∧
    LIST_REL (λv x. v_inv c v refs (x,f,tf,heap)) root_vars vars ∧ PERM roots root_vars ∧ good_dimindex (:α) ∧
    IMAGE (FAPPLY tf) (domain s1) ⊆ set p1 ∧ IMAGE (FAPPLY f) (domain refs DIFF domain r1) ⊆ set p1 ∧
    FDOM f ⊆ domain refs ∧ subspt r1 refs ∧ (lims.arch_64_bit ⇔ dimindex (:α) = 64) ∧
    size_of lims roots r1 s1 = (n2,r2,s2) ⇒
    ∃p2.
      SUM (MAP (lookup_len heap) p2) ≤ n2 + SUM (MAP (lookup_len heap) p1) ∧ traverse_heap heap p1 vars p2 ∧
      subspt r2 refs ∧ IMAGE (FAPPLY tf) (domain s2) ⊆ set p2 ∧ IMAGE (FAPPLY f) (domain refs DIFF domain r2) ⊆ set p2 -/
theorem soundness_size_of {α : Type} [Nonempty α] (f : fmap Nat Nat) (c : config) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (lims : limits) (roots : List v) (r1 : spt (ref v)) (s1 : spt Unit) (root_vars : List v) (vars : List (heap_address (word_loc α))) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit) (p1 : List Nat) (refs : spt (ref v)) :
    (∀ (n : Nat), reachable_refs root_vars refs n ∧ IN n (FDOM f) → bc_ref_inv c n refs (f, tf, heap, be)) ∧
        no_thunks_in_refs refs ∧
          LIST_REL (fun v x => v_inv c v refs (x, f, tf, heap)) root_vars vars ∧
            PERM roots root_vars ∧
              good_dimindex α ∧
                SUBSET (IMAGE (FAPPLY tf) (domain s1)) (LIST_TO_SET p1) ∧
                  SUBSET (IMAGE (FAPPLY f) (DIFF (domain refs) (domain r1))) (LIST_TO_SET p1) ∧
                    SUBSET (FDOM f) (domain refs) ∧
                      subspt r1 refs ∧
                        limits.arch_64_bit lims = (dimindex α = 64) ∧ size_of lims roots r1 s1 = (n2, r2, s2) →
      ∃ p2,
        SUM (MAP (lookup_len heap) p2) ≤ n2 + SUM (MAP (lookup_len heap) p1) ∧
          traverse_heap heap p1 vars p2 ∧
            subspt r2 refs ∧
              SUBSET (IMAGE (FAPPLY tf) (domain s2)) (LIST_TO_SET p2) ∧
                SUBSET (IMAGE (FAPPLY f) (DIFF (domain refs) (domain r2))) (LIST_TO_SET p2) := by
  replayed

/- HOL4: ∀heap1 ps vars ps2. traverse_heap heap1 ps vars ps2 ⇒ set ps ⊆ set ps2 -/
theorem traverse_heap_reachable_set_mono {α β : Type} [Nonempty α] [Nonempty β] (heap1 : List (heap_element α β)) (ps : List Nat) (vars : List (heap_address α)) (ps2 : List Nat) :
    traverse_heap heap1 ps vars ps2 → SUBSET (LIST_TO_SET ps) (LIST_TO_SET ps2) := by
  replayed

/- HOL4: ∀heap ps vars ps2.
    traverse_heap heap ps vars ps2 ⇒
    ∀vars2.
      (∀y z. MEM y ps ∧ gc_edge heap y z ⇒ MEM z ps ∨ ∃t. MEM (Pointer z t) (vars ++ vars2)) ⇒
      set ps ⊆ set ps2 ∧ (∀y t. MEM (Pointer y t) vars ⇒ MEM y ps2 ∨ ∃t. MEM (Pointer y t) vars2) ∧
      ∀y z. MEM y ps2 ∧ gc_edge heap y z ⇒ MEM z ps2 ∨ ∃t. MEM (Pointer z t) vars2 -/
theorem traverse_heap_reachable_aux_vars_gc_edge {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (ps : List Nat) (vars : List (heap_address α)) (ps2 : List Nat) :
    traverse_heap heap ps vars ps2 →
      ∀ (vars2 : List (heap_address α)),
        (∀ (y z : Nat),
            MEM y ps ∧ gc_edge heap y z →
              MEM z ps ∨ ∃ t, MEM (heap_address.Pointer z t) (APPEND vars vars2)) →
          SUBSET (LIST_TO_SET ps) (LIST_TO_SET ps2) ∧
            (∀ (y : Nat) (t : α),
                MEM (heap_address.Pointer y t) vars →
                  MEM y ps2 ∨ ∃ t, MEM (heap_address.Pointer y t) vars2) ∧
              ∀ (y z : Nat),
                MEM y ps2 ∧ gc_edge heap y z →
                  MEM z ps2 ∨ ∃ t, MEM (heap_address.Pointer z t) vars2 := by
  replayed

/- HOL4: traverse_heap heap [] vars ps2 ⇒ ∀p x. (gc_edge heap)꙳ p x ⇒ MEM p ps2 ⇒ MEM x ps2 -/
theorem traverse_heap_reachable_RTC_gc_edge {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (vars : List (heap_address α)) (ps2 : List Nat) :
    traverse_heap heap [] vars ps2 →
      ∀ (p x : Nat), RTC (gc_edge heap) p x → MEM p ps2 → MEM x ps2 := by
  replayed

/- HOL4: traverse_heap heap1 [] vars p2 ∧ reachable_addresses vars heap1 x ⇒ MEM x p2 -/
theorem traverse_heap_reachable {α β : Type} [Nonempty α] [Nonempty β] (heap1 : List (heap_element α β)) (vars : List (heap_address α)) (p2 : List Nat) (x : Nat) :
    traverse_heap heap1 [] vars p2 ∧ reachable_addresses vars heap1 x → MEM x p2 := by
  replayed

/- HOL4: ∀xs ys. LIST_REL stack_rel xs ys ⇒ set (enc_stack ys) ⊆ set (MAP SND (flat xs ys)) -/
theorem stack_rel_imp_subset {α : Type} [Nonempty α] (xs : List stack) (ys : List (stack_frame α)) :
    LIST_REL stack_rel xs ys → SUBSET (LIST_TO_SET (enc_stack ys)) (LIST_TO_SET (MAP Prod.snd (flat xs ys))) := by
  replayed

/- HOL4: ∀m1 m2. (∀k. lookup k m1 = lookup k m2) ⇒ PERM (toList m1) (toList m2) -/
theorem PERM_toList_lookup_eq {α : Type} [Nonempty α] (m1 : spt α) (m2 : spt α) :
    (∀ (k : Nat), lookup k m1 = lookup k m2) → PERM (toList m1) (toList m2) := by
  replayed

/- HOL4: ∀xs. (∀x. MEM x xs ⇒ ∃y. P x y) ⇒ ∃ys. LIST_REL P xs ys -/
theorem LIST_REL_exists_witness {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop) (xs : List α) :
    (∀ (x : α), MEM x xs → ∃ y, P x y) → ∃ ys, LIST_REL P xs ys := by
  replayed

/- HOL4: ∀args x' vals.
    get_vars args locals = SOME vals ⇒
    ∃dups.
      PERM (vals ++ toList (inter locals x')) (dups ++ toList (inter locals (list_insert args x'))) ∧
      set dups ⊆ set vals ∧ set vals ⊆ set (toList (inter locals (list_insert args x'))) -/
theorem get_vars_PERM_toList_inter {α : Type} [Nonempty α] (locals : spt α) (args : List Nat) (x' : spt Unit) (vals : List α) :
    dataSem.get_vars args locals = some vals →
      ∃ dups,
        PERM (APPEND vals (toList (inter locals x'))) (APPEND dups (toList (inter locals (list_insert args x')))) ∧
          SUBSET (LIST_TO_SET dups) (LIST_TO_SET vals) ∧
            SUBSET (LIST_TO_SET vals) (LIST_TO_SET (toList (inter locals (list_insert args x')))) := by
  replayed

/- HOL4: ∀lims roots2 dups root_vars vars n2 r2 s2 refs c f tf heap be.
    (∀n. reachable_refs root_vars refs n ∧ n ∈ FDOM f ⇒ bc_ref_inv c n refs (f,tf,heap,be)) ∧ no_thunks_in_refs refs ∧
    LIST_REL (λv x. v_inv c v refs (x,f,tf,heap)) root_vars vars ∧ PERM roots2 (dups ++ root_vars) ∧
    set dups ⊆ set root_vars ∧ good_dimindex (:α) ∧ FDOM f ⊆ domain refs ∧ (lims.arch_64_bit ⇔ dimindex (:α) = 64) ∧
    size_of lims roots2 refs LN = (n2,r2,s2) ⇒
    ∃p2. SUM (MAP (lookup_len heap) p2) ≤ n2 ∧ ∀x. reachable_addresses vars heap x ⇒ MEM x p2 -/
theorem soundness_size_of_gen {α : Type} [Nonempty α] (lims : limits) (roots2 : List v) (dups : List v) (root_vars : List v) (vars : List (heap_address (word_loc α))) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit) (refs : spt (ref v)) (c : config) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) :
    (∀ (n : Nat), reachable_refs root_vars refs n ∧ IN n (FDOM f) → bc_ref_inv c n refs (f, tf, heap, be)) ∧
        no_thunks_in_refs refs ∧
          LIST_REL (fun v x => v_inv c v refs (x, f, tf, heap)) root_vars vars ∧
            PERM roots2 (APPEND dups root_vars) ∧
              SUBSET (LIST_TO_SET dups) (LIST_TO_SET root_vars) ∧
                good_dimindex α ∧
                  SUBSET (FDOM f) (domain refs) ∧
                    limits.arch_64_bit lims = (dimindex α = 64) ∧ size_of lims roots2 refs LN = (n2, r2, s2) →
      ∃ p2, SUM (MAP (lookup_len heap) p2) ≤ n2 ∧ ∀ (x : Nat), reachable_addresses vars heap x → MEM x p2 := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒
  FLOOKUP t.store AllocSize = SOME (Word (alloc_size k)) ∧ isEmpty s.locals ∧ t.locals = ⦕ 0 ↦ Loc l1 l2 ⦖ ⇒
  ∃t2 wl m st w1 w2 stack.
    t.gc_fun (enc_stack t.stack,t.memory,t.mdomain,t.store) = SOME (wl,m,st) ∧ dec_stack wl t.stack = SOME stack ∧
    FLOOKUP st (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ FLOOKUP st AllocSize = SOME (Word (alloc_size k)) ∧
    (has_space (Word (alloc_size k)) (t with store := st) = SOME F ∧ c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
     ∀roots2 dups n2 r2 s2.
       PERM roots2 (dups ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
       set dups ⊆ set (FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
       size_of s.limits roots2 s.refs LN = (n2,r2,s2) ⇒
       s.limits.heap_limit < n2 + k) ∧
    state_rel c l1 l2 (s with space := 0) (t with <|stack := stack; store := st; memory := m|>) NONE locs -/
theorem state_rel_gc_gen {α β γ δ ε ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (k : Nat) :
    state_rel c l1 l2 s t none locs →
      FLOOKUP (wordSem.state.store t) AllocSize = some (Word (alloc_size k)) ∧
          dataSem.state.locals s = LN ∧ wordSem.state.locals t = LS (Loc l1 l2) →
        ∃ (t2 : β),
          ∃ (wl : List (word_loc α)),
            ∃ (m : word α → word_loc α),
              ∃ (st : fmap store_name (word_loc α)),
                ∃ (w1 : δ),
                  ∃ (w2 : ε),
                    ∃ (stack : List (stack_frame α)),
                      wordSem.state.gc_fun t
                            (enc_stack (wordSem.state.stack t), wordSem.state.memory t, wordSem.state.mdomain t,
                              wordSem.state.store t) =
                          some (wl, m, st) ∧
                        dec_stack wl (wordSem.state.stack t) = some stack ∧
                          FLOOKUP st (Temp (n2w (29 : Nat))) = FLOOKUP (wordSem.state.store t) (Temp (n2w (29 : Nat))) ∧
                            FLOOKUP st AllocSize = some (Word (alloc_size k)) ∧
                              (has_space (Word (alloc_size k) : word_loc α) { t with store := st } = some False ∧
                                    ¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                                      no_thunks_in_refs (dataSem.state.refs s) →
                                  ∀ (roots2 dups : List v) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit),
                                    PERM roots2
                                          (APPEND (APPEND dups (FLAT (MAP extract_stack (dataSem.state.stack s))))
                                            [the_global (dataSem.state.global s)]) ∧
                                        SUBSET (LIST_TO_SET dups)
                                            (LIST_TO_SET
                                              (APPEND (FLAT (MAP extract_stack (dataSem.state.stack s)))
                                                [the_global (dataSem.state.global s)])) ∧
                                          size_of (dataSem.state.limits s) roots2 (dataSem.state.refs s) LN =
                                            (n2, r2, s2) →
                                      limits.heap_limit (dataSem.state.limits s) < n2 + k) ∧
                                state_rel c l1 l2 { s with space := (0 : Nat) }
                                  { t with store := st, stack := stack, memory := m } none locs := by
  replayed

/- HOL4: cut_env names s.locals = SOME x ⇒ size_of_heap (call_env [] ss (push_env x F s)) = size_of_heap (s with locals := x) -/
theorem size_of_heap_call_push_env {α β : Type} [Nonempty α] [Nonempty β] (names : spt Unit) (s : dataSem.state α β) (x : spt v) (ss : Option Nat) :
    dataSem.cut_env names (dataSem.state.locals s) = some x →
      size_of_heap (dataSem.call_env [] ss (dataSem.push_env x False s)) = size_of_heap { s with locals := x } := by
  replayed

/- HOL4: let
    t0 = call_env [Loc l1 l2] ss (push_env y NONE t)
  in
    cut_env names s.locals = SOME x ∧ state_rel c l1 l2 s t NONE locs ∧
    FLOOKUP t.store AllocSize = SOME (Word (alloc_size k)) ∧ cut_envs (adjust_sets names) t.locals = SOME y ⇒
    ∃t2 wl m st w1 w2 stack.
      t0.gc_fun (enc_stack t0.stack,t0.memory,t0.mdomain,t0.store) = SOME (wl,m,st) ∧
      dec_stack wl t0.stack = SOME stack ∧ pop_env (t0 with <|stack := stack; store := st; memory := m|>) = SOME t2 ∧
      FLOOKUP t2.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧
      FLOOKUP t2.store AllocSize = SOME (Word (alloc_size k)) ∧
      (has_space (Word (alloc_size k)) t2 = SOME F ∧ c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
       ∀roots2 dups n2 r2 s2.
         PERM roots2 (dups ++ toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
         set dups ⊆ set (toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
         size_of s.limits roots2 s.refs LN = (n2,r2,s2) ⇒
         s.limits.heap_limit < n2 + k) ∧
      state_rel c l1 l2
        (s with
         <|locals := x; space := 0;
           stack_max :=
             OPTION_MAP2 MAX (OPTION_MAP2 MAX s.stack_max (size_of_stack (Env s.locals_size x::s.stack)))
               (OPTION_MAP2 $+ (size_of_stack (Env s.locals_size x::s.stack)) ss)|>) t2 NONE locs -/
theorem gc_lemma_gen {α β γ δ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ffi] (names : spt Unit) (s : dataSem.state γ ffi) (x : spt v) (c : config) (l1 : Nat) (l2 : Nat) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (k : Nat) (y : spt (word_loc α) × spt (word_loc α)) (ss : Option Nat) :
    let t0 := wordSem.call_env [Loc l1 l2] ss (wordSem.push_env y none t);
    dataSem.cut_env names (dataSem.state.locals s) = some x ∧
        state_rel c l1 l2 s t none locs ∧
          FLOOKUP (wordSem.state.store t) AllocSize = some (Word (alloc_size k)) ∧
            cut_envs (adjust_sets names) (wordSem.state.locals t) = some y →
      ∃ (t2 : wordSem.state α γ ffi),
        ∃ (wl : List (word_loc α)),
          ∃ (m : word α → word_loc α),
            ∃ (st : fmap store_name (word_loc α)),
              ∃ (w1 : β),
                ∃ (w2 : δ),
                  ∃ (stack : List (stack_frame α)),
                    wordSem.state.gc_fun t0
                          (enc_stack (wordSem.state.stack t0), wordSem.state.memory t0, wordSem.state.mdomain t0,
                            wordSem.state.store t0) =
                        some (wl, m, st) ∧
                      dec_stack wl (wordSem.state.stack t0) = some stack ∧
                        wordSem.pop_env { t0 with store := st, stack := stack, memory := m } = some t2 ∧
                          FLOOKUP (wordSem.state.store t2) (Temp (n2w (29 : Nat))) =
                              FLOOKUP (wordSem.state.store t) (Temp (n2w (29 : Nat))) ∧
                            FLOOKUP (wordSem.state.store t2) AllocSize = some (Word (alloc_size k)) ∧
                              (has_space (Word (alloc_size k) : word_loc α) t2 = some False ∧
                                    ¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                                      no_thunks_in_refs (dataSem.state.refs s) →
                                  ∀ (roots2 dups : List v) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit),
                                    PERM roots2
                                          (APPEND
                                            (APPEND (APPEND dups (toList x))
                                              (FLAT (MAP extract_stack (dataSem.state.stack s))))
                                            [the_global (dataSem.state.global s)]) ∧
                                        SUBSET (LIST_TO_SET dups)
                                            (LIST_TO_SET
                                              (APPEND
                                                (APPEND (toList x) (FLAT (MAP extract_stack (dataSem.state.stack s))))
                                                [the_global (dataSem.state.global s)])) ∧
                                          size_of (dataSem.state.limits s) roots2 (dataSem.state.refs s) LN =
                                            (n2, r2, s2) →
                                      limits.heap_limit (dataSem.state.limits s) < n2 + k) ∧
                                state_rel c l1 l2
                                  { s with
                                    locals := x,
                                    stack_max :=
                                      OPTION_MAP2 MAX
                                        (OPTION_MAP2 MAX (dataSem.state.stack_max s)
                                          (size_of_stack
                                            (dataSem.stack.Env (dataSem.state.locals_size s) x :: dataSem.state.stack s)))
                                        (OPTION_MAP2 HAdd.hAdd
                                          (size_of_stack
                                            (dataSem.stack.Env (dataSem.state.locals_size s) x :: dataSem.state.stack s))
                                          ss),
                                    space := (0 : Nat) }
                                  t2 none locs := by
  replayed

/- HOL4: (case gc (push_env y NONE t5) of
     NONE => (SOME Error,x)
   | SOME s' => case pop_env s' of NONE => (SOME Error,flush_state T s') | SOME v => f v) = (res,t) ⇒
  (case gc (call_env [Loc l1 l2] (SOME 0) (push_env y NONE t5)) of
     NONE => (SOME Error,x)
   | SOME s' => case pop_env s' of NONE => (SOME Error,flush_state T s') | SOME v => f v) = (res,t) -/
theorem gc_add_call_env {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (y : spt (word_loc β) × spt (word_loc β)) (t5 : wordSem.state β γ δ) (x : wordSem.state β γ δ) (f : wordSem.state β γ δ → Option (wordSem.result α) × wordSem.state β γ δ) (res : Option (wordSem.result α)) (t : wordSem.state β γ δ) (l1 : Nat) (l2 : Nat) :
    (match gc (wordSem.push_env y none t5) with
        | none => (some Error, x)
        | some s' =>
          match wordSem.pop_env s' with
          | none => (some Error, flush_state True s')
          | some v => f v) =
        (res, t) →
      (match gc (wordSem.call_env [Loc l1 l2] (some 0) (wordSem.push_env y none t5)) with
        | none => (some Error, x)
        | some s' =>
          match wordSem.pop_env s' with
          | none => (some Error, flush_state True s')
          | some v => f v) =
        (res, t) := by
  replayed_by_kernel

/- HOL4: has_space (Word (alloc_size k)) r = SOME T ∧ state_rel c l1 l2 s r NONE locs ⇒
  state_rel c l1 l2 (s with space := k) r NONE locs -/
theorem has_space_state_rel {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (k : Nat) (r : wordSem.state α γ ffi) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (locs : List (Nat × Nat)) :
    has_space (Word (alloc_size k) : word_loc α) r = some True ∧ state_rel c l1 l2 s r none locs →
      state_rel c l1 l2 { s with space := k } r none locs := by
  replayed

/- HOL4: evaluate (q,t) = (NONE,t1) ⇒ evaluate (q,inc_clock ck t) = (NONE,inc_clock ck t1) -/
theorem evaluate_IMP_inc_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (q : wordLang.prog) (t : wordSem.state α β γ) (t1 : wordSem.state α β γ) (ck : Nat) :
    wordSem.evaluate (q, t) = (none, t1) → wordSem.evaluate (q, inc_clock ck t) = (none, inc_clock ck t1) := by
  hol4 ⟨⟩ (rw_ [inc_clock_def]
  \\ match_mp_tac evaluate_add_clock
  \\ fs [])

/- HOL4: evaluate (q,t) = (SOME (Exception x y),t1) ⇒ evaluate (q,inc_clock ck t) = (SOME (Exception x y),inc_clock ck t1) -/
theorem evaluate_IMP_inc_clock_Ex {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (q : wordLang.prog) (t : wordSem.state α β γ) (x : word_loc α) (y : word_loc α) (t1 : wordSem.state α β γ) (ck : Nat) :
    wordSem.evaluate (q, t) = (some (Exception x y), t1) →
      wordSem.evaluate (q, inc_clock ck t) = (some (Exception x y), inc_clock ck t1) := by
  hol4 ⟨⟩ (rw_ [inc_clock_def]
  \\ match_mp_tac evaluate_add_clock
  \\ fs [])

/- HOL4: get_var n (inc_clock k s) = get_var n s -/
theorem get_var_inc_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (k : Nat) (s : wordSem.state α β γ) :
    wordSem.get_var n (inc_clock k s) = wordSem.get_var n s := by
  hol4 ⟨⟩ (fs [wordSem.get_var_def, inc_clock_def])

/- HOL4: get_vars n (inc_clock k s) = get_vars n s -/
theorem get_vars_inc_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : List Nat) (k : Nat) (s : wordSem.state α β γ) :
    wordSem.get_vars n (inc_clock k s) = wordSem.get_vars n s := by
  hol4 ⟨⟩ (Induct_on n
  \\ fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs [get_var_inc_clock])

/- HOL4: set_var n x (inc_clock ck t) = inc_clock ck (set_var n x t) -/
theorem set_var_inc_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (x : word_loc α) (ck : Nat) (t : wordSem.state α β γ) :
    wordSem.set_var n x (inc_clock ck t) = inc_clock ck (wordSem.set_var n x t) := by
  hol4 ⟨⟩ (fs [wordSem.set_var_def, inc_clock_def])

/- HOL4: w2n (-1w) ≤ w2n w ⇔ w + 1w = 0w -/
theorem w2n_minus_1_LESS_EQ {α : Type} [Nonempty α] (w : word α) :
    (w2n (word_2comp (n2w 1) : word α) ≤ w2n w) = (word_add w (n2w 1) = n2w 0) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ bytes_in_word * w + 1w ≠ 0w -/
theorem bytes_in_word_ADD_1_NOT_ZERO {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → ¬word_add (word_mul bytes_in_word w) (n2w 1) = n2w 0 := by
  replayed

/- HOL4: (option_le (OPTION_MAP2 MAX n m) n ⇔ option_le m n) ∧ (option_le (OPTION_MAP2 MAX m n) n ⇔ option_le m n) -/
theorem option_le_OPTION_MAP2_MAX (n : Option Nat) (m : Option Nat) :
    option_le (OPTION_MAP2 MAX n m) n = option_le m n ∧ option_le (OPTION_MAP2 MAX m n) n = option_le m n := by
  hol4 ⟨⟩ (Cases_on m
  \\ Cases_on n
  \\ fs [])

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧ alloc (alloc_size k) (adjust_sets names) t = (q,r) ⇒
  (q = SOME NotEnoughSpace ⇒
   r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
   (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
    ∀roots2 dups n2 r2 s2.
      PERM roots2 (dups ++ toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
      set dups ⊆ set (toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
      size_of s.limits roots2 s.refs LN = (n2,r2,s2) ⇒
      s.limits.heap_limit < n2 + k)) ∧
  (q ≠ SOME NotEnoughSpace ⇒
   state_rel c l1 l2 (s with <|locals := x; space := k|>) r NONE locs ∧ alloc_size k ≠ -1w ∧
   FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ r.code = t.code ∧ r.code_buffer = t.code_buffer ∧
   r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem alloc_lemma_gen {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (k : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env names (dataSem.state.locals s) = some x ∧ alloc (alloc_size k) (adjust_sets names) t = (q, r) →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                ∀ (roots2 dups : List v) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit),
                  PERM roots2
                        (APPEND (APPEND (APPEND dups (toList x)) (FLAT (MAP extract_stack (dataSem.state.stack s))))
                          [the_global (dataSem.state.global s)]) ∧
                      SUBSET (LIST_TO_SET dups)
                          (LIST_TO_SET
                            (APPEND (APPEND (toList x) (FLAT (MAP extract_stack (dataSem.state.stack s))))
                              [the_global (dataSem.state.global s)])) ∧
                        size_of (dataSem.state.limits s) roots2 (dataSem.state.refs s) LN = (n2, r2, s2) →
                    limits.heap_limit (dataSem.state.limits s) < n2 + k)) ∧
        (¬q = some NotEnoughSpace →
          state_rel c l1 l2 { s with locals := x, space := k } r none locs ∧
            ¬(alloc_size k : word α) = word_2comp (n2w 1) ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧ alloc (alloc_size k) (adjust_sets names) t = (q,r) ⇒
  (q = SOME NotEnoughSpace ⇒
   r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
   (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒ s.limits.heap_limit < size_of_heap (cut_locals names s) + k)) ∧
  (q ≠ SOME NotEnoughSpace ⇒
   state_rel c l1 l2 (s with <|locals := x; space := k|>) r NONE locs ∧ alloc_size k ≠ -1w ∧
   FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ r.code = t.code ∧ r.code_buffer = t.code_buffer ∧
   r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem alloc_lemma {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (k : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env names (dataSem.state.locals s) = some x ∧ alloc (alloc_size k) (adjust_sets names) t = (q, r) →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                limits.heap_limit (dataSem.state.limits s) < size_of_heap (cut_locals names s) + k)) ∧
        (¬q = some NotEnoughSpace →
          state_rel c l1 l2 { s with locals := x, space := k } r none locs ∧
            ¬(alloc_size k : word α) = word_2comp (n2w 1) ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  replayed

/- HOL4: ODD n ⇒ cut_names (adjust_set the_names) (insert n w s) = cut_names (adjust_set the_names) s -/
theorem cut_names_adjust_set_insert_ODD {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (the_names : spt β) (w : α) (s : spt α) :
    ODD n → cut_names (adjust_set the_names) (sptree.insert n w s) = cut_names (adjust_set the_names) s := by
  replayed

/- HOL4: ODD n ⇒ cut_env (adjust_sets names) (insert n w s) = cut_env (adjust_sets names) s -/
theorem cut_env_adjust_sets_ODD {α : Type} [Nonempty α] (n : Nat) (names : spt Unit) (w : α) (s : spt α) :
    ODD n → wordSem.cut_env (adjust_sets names) (sptree.insert n w s) = wordSem.cut_env (adjust_sets names) s := by
  replayed

/- HOL4: ODD n ⇒ cut_envs (adjust_sets names) (insert n w s) = cut_envs (adjust_sets names) s -/
theorem cut_envs_adjust_sets_ODD {α : Type} [Nonempty α] (n : Nat) (names : spt Unit) (w : α) (s : spt α) :
    ODD n → cut_envs (adjust_sets names) (sptree.insert n w s) = cut_envs (adjust_sets names) s := by
  replayed

/- HOL4: alloc k (adjust_sets names) (t with locals := insert 1 w t.locals) = alloc k (adjust_sets names) t -/
theorem alloc_locals_insert_1 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : word α) (names : spt Unit) (w : word_loc α) (t : wordSem.state α β γ) :
    alloc k (adjust_sets names) { t with locals := sptree.insert 1 w (wordSem.state.locals t) } =
      alloc k (adjust_sets names) t := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒ ∃r. evaluate (GiveUp,t) = (SOME NotEnoughSpace,r) ∧ r.ffi = s.ffi ∧ t.ffi = s.ffi -/
theorem evaluate_GiveUp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t none locs →
      ∃ r,
        wordSem.evaluate (GiveUp, t) = (some NotEnoughSpace, r) ∧
          wordSem.state.ffi r = dataSem.state.ffi s ∧ wordSem.state.ffi t = dataSem.state.ffi s := by
  replayed

/- HOL4: insert 3 x (insert 1 y t) = insert 1 y (insert 3 x t) -/
theorem insert_insert_3_1 {α : Type} [Nonempty α] (x : α) (y : α) (t : spt α) :
    sptree.insert 3 x (sptree.insert 1 y t) = sptree.insert 1 y (sptree.insert 3 x t) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ w ≪ shift (dimindex (:α)) = w * bytes_in_word -/
theorem shift_lsl {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word := by
  hol4 ⟨⟩ (rw_ [good_dimindex_def, backend_common.word_shift_def, bytes_in_word_def]
  \\ fs [WORD_MUL_LSL])

/- HOL4: good_dimindex (:α) ⇒ alloc_size (dimword (:α)) = -1w -/
theorem alloc_size_dimword {α : Type} [Nonempty α] :
    good_dimindex α → (alloc_size (dimword α) : word α) = word_2comp (n2w 1) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧
  alloc (-1w) (adjust_sets names) t = (q,r) ⇒
  (q = SOME NotEnoughSpace ⇒ r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max) ∧ q = SOME NotEnoughSpace -/
theorem alloc_fail {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    good_dimindex α ∧
        state_rel c l1 l2 s t none locs ∧
          dataSem.cut_env names (dataSem.state.locals s) = some x ∧
            alloc (word_2comp (n2w 1)) (adjust_sets names) t = (q, r) →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧ option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s)) ∧
        q = some NotEnoughSpace := by
  replayed

/- HOL4: ((∀s i. word_exp s (Const i) = SOME (Word (i2w i))) ∧ (∀v s. word_exp s (Var v) = get_var v s) ∧
   (∀s name. word_exp s (Lookup name) = get_store name s) ∧
   (∀s addr.
      word_exp s (Load addr) =
      case word_exp s addr of NONE => NONE | SOME (Word w) => mem_load w s | SOME (Loc v6 v7) => NONE) ∧
   (∀wexps s op.
      word_exp s (Op op wexps) =
      case the_words (MAP (word_exp s) wexps) of NONE => NONE | SOME ws => OPTION_MAP Word (word_op op ws)) ∧
   ∀wexp1 wexp sh s.
     word_exp s (Shift sh wexp wexp1) =
     case (word_exp s wexp,word_exp s wexp1) of
       (NONE,v3) => NONE
     | (SOME (Word w),NONE) => NONE
     | (SOME (Word w),SOME (Word w1)) => OPTION_MAP Word (word_sh sh w (w2n w1))
     | (SOME (Word w),SOME (Loc v18 v19)) => NONE
     | (SOME (Loc v10 v11),v3) => NONE) ∧
  (∀op ws.
     word_op op ws =
     case (op,ws) of
       (Add,ws) => SOME (FOLDR $+ 0w ws)
     | (Sub,[]) => NONE
     | (Sub,[w1]) => NONE
     | (Sub,[w1; w2]) => SOME (w1 − w2)
     | (Sub,w1::w2::v14::v15) => NONE
     | (And,ws) => SOME (FOLDR $&& (¬0w) ws)
     | (Or,ws) => SOME (FOLDR $|| 0w ws)
     | (Xor,ws) => SOME (FOLDR $?? 0w ws)) ∧
  (∀sh w n.
     word_sh sh w n =
     if n ≠ 0 ∧ n ≥ dimindex (:α) then NONE
     else case sh of Lsl => SOME (w ≪ n) | Lsr => SOME (w ⋙ n) | Asr => SOME (w ≫ n) | Ror => SOME (w ⇄ n)) ∧
  (∀v s. get_var v s = lookup v s.locals) ∧
  ((∀n s. get_var_imm (Reg n) s = get_var n s) ∧ ∀w s. get_var_imm (Imm w) s = SOME (Word (i2w w))) ∧
  (the_words [] = SOME [] ∧
   ∀w ws.
     the_words (w::ws) =
     case (w,the_words ws) of
       (NONE,v3) => NONE
     | (SOME (Word x),NONE) => NONE
     | (SOME (Word x),SOME xs) => SOME (x::xs)
     | (SOME (Loc v10 v11),v3) => NONE) ∧ (∀v s. get_store v s = FLOOKUP s.store v) ∧
  ∀k2 v t k1. lookup k1 (insert k2 v t) = if k1 = k2 then SOME v else lookup k1 t -/
theorem word_exp_rw {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] :
    ((∀ (s : wordSem.state α γ ffi) (i : Int), word_exp s (Const i) = some (Word (i2w i))) ∧
        (∀ (v : Nat) (s : wordSem.state α γ ffi), word_exp s (Var v) = wordSem.get_var v s) ∧
          (∀ (s : wordSem.state α γ ffi) (name : store_name), word_exp s (Lookup name) = get_store name s) ∧
            (∀ (s : wordSem.state α γ ffi) (addr : exp),
                word_exp s (Load addr) =
                  match word_exp s addr with
                  | none => none
                  | some v1 =>
                    match v1 with
                    | .Word w => mem_load w s
                    | .Loc _ _ => none) ∧
              (∀ (wexps : List exp) (s : wordSem.state α γ ffi) (op : binop),
                  word_exp s (Op op wexps) =
                    match the_words (MAP (word_exp s) wexps) with
                    | none => none
                    | some ws => OPTION_MAP Word (word_op op ws)) ∧
                ∀ (wexp1 wexp : exp) (sh : shift) (s : wordSem.state α γ ffi),
                  word_exp s (Shift sh wexp wexp1) =
                    match (word_exp s wexp, word_exp s wexp1) with
                    | (v2, v3) =>
                      match v2 with
                      | none => none
                      | some v5 =>
                        match v5 with
                        | .Word w =>
                          (match v3 with
                          | none => none
                          | some v13 =>
                            match v13 with
                            | .Word w1 => OPTION_MAP Word (word_sh sh w (w2n w1))
                            | .Loc _ _ => none)
                        | .Loc _ _ => none) ∧
      (∀ (op : binop) (ws : List (word α)),
          word_op op ws =
            match (op, ws) with
            | (v2, ws) =>
              match v2 with
              | .Add => some (FOLDR word_add (n2w 0) ws)
              | .Sub =>
                (match ws with
                | [] => none
                | w1 :: v7 =>
                  match v7 with
                  | [] => none
                  | w2 :: v11 =>
                    match v11 with
                    | [] => some (word_sub w1 w2)
                    | _ :: _ => none)
              | .And => some (FOLDR word_and (word_1comp (n2w 0)) ws)
              | .Or => some (FOLDR word_or (n2w 0) ws)
              | .Xor => some (FOLDR word_xor (n2w 0) ws)) ∧
        (∀ (sh : shift) (w : word α) (n : Nat),
            word_sh sh w n =
              if ¬n = 0 ∧ n ≥ dimindex α then none
              else
                match sh with
                | .Lsl => some (word_lsl w n)
                | .Lsr => some (word_lsr w n)
                | .Asr => some (word_asr w n)
                | .Ror => some (word_ror w n)) ∧
          (∀ (v : Nat) (s : wordSem.state α γ ffi), wordSem.get_var v s = lookup v (wordSem.state.locals s)) ∧
            ((∀ (n : Nat) (s : wordSem.state α γ ffi), get_var_imm (Reg n) s = wordSem.get_var n s) ∧
                ∀ (w : Int) (s : wordSem.state α γ ffi), get_var_imm (Imm w) s = some (Word (i2w w))) ∧
              ((the_words [] : Option (List (word α))) = some [] ∧
                  ∀ (w : Option (word_loc α)) (ws : List (Option (word_loc α))),
                    the_words (w :: ws) =
                      match (w, the_words ws) with
                      | (v2, v3) =>
                        match v2 with
                        | none => none
                        | some v5 =>
                          match v5 with
                          | .Word x =>
                            (match v3 with
                            | none => none
                            | some xs => some (x :: xs))
                          | .Loc _ _ => none) ∧
                (∀ (v : store_name) (s : wordSem.state α γ ffi), get_store v s = FLOOKUP (wordSem.state.store s) v) ∧
                  ∀ (k2 : Nat) (v : α) (t : spt α) (k1 : Nat),
                    lookup k1 (sptree.insert k2 v t) = if k1 = k2 then some v else lookup k1 t := by
  replayed_by_kernel

/- HOL4: get_var n (set_var m x y) = if n = m then SOME x else get_var n y -/
theorem get_var_set_var_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (m : Nat) (x : word_loc α) (y : wordSem.state α β γ) :
    wordSem.get_var n (wordSem.set_var m x y) = if n = m then some x else wordSem.get_var n y := by
  hol4 ⟨⟩ (fs [wordSem.get_var_def, wordSem.set_var_def, lookup_insert])

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧ cut_env (adjust_sets names) t.locals = SOME y ⇒
  state_rel c l1 l2 (s with locals := x) (t with locals := y) NONE locs -/
theorem state_rel_cut_env_cut_env {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (y : spt (word_loc γ)) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env names (dataSem.state.locals s) = some x ∧
          wordSem.cut_env (adjust_sets names) (wordSem.state.locals t) = some y →
      state_rel c l1 l2 { s with locals := x } { t with locals := y } none locs := by
  replayed

/- HOL4: k ∈ domain (adjust_set s) ⇒ EVEN k -/
theorem domain_adjust_set_EVEN {α : Type} [Nonempty α] (k : Nat) (s : spt α) :
    IN k (domain (adjust_set s)) → EVEN k := by
  hol4 ⟨⟩ (fs [adjust_set_def, domain_lookup, lookup_fromAList]
  \\ rw_ []
  \\ fs []
  \\ imp_res_tac ALOOKUP_MEM
  \\ fs [MEM_MAP]
  \\ pairarg_tac
  \\ fs [EVEN_adjust_var])

/- HOL4: ODD n ⇒ cut_env (adjust_sets names) (insert n w t) = cut_env (adjust_sets names) t -/
theorem cut_env_adjust_sets_insert_ODD {α : Type} [Nonempty α] (n : Nat) (names : spt Unit) (w : α) (t : spt α) :
    ODD n → wordSem.cut_env (adjust_sets names) (sptree.insert n w t) = wordSem.cut_env (adjust_sets names) t := by
  replayed

/- HOL4: ODD n ⇒ cut_envs (adjust_sets names) (insert n w t) = cut_envs (adjust_sets names) t -/
theorem cut_envs_adjust_sets_insert_ODD {α : Type} [Nonempty α] (n : Nat) (names : spt Unit) (w : α) (t : spt α) :
    ODD n → cut_envs (adjust_sets names) (sptree.insert n w t) = cut_envs (adjust_sets names) t := by
  replayed

/- HOL4: cut_names (insert 1 () (adjust_set names)) (insert 1 w t) =
  case cut_names (adjust_set names) t of NONE => NONE | SOME e => SOME (insert 1 w e) -/
theorem cut_names_insert_1_insert_1 {α β : Type} [Nonempty α] [Nonempty β] (names : spt β) (w : α) (t : spt α) :
    cut_names (sptree.insert 1 () (adjust_set names)) (sptree.insert 1 w t) =
      match cut_names (adjust_set names) t with
      | none => none
      | some e => some (sptree.insert 1 w e) := by
  replayed_by_kernel

/- HOL4: alloc k names t = (NONE,s1) ∧ t.gc_fun = word_gc_fun c ∧ FLOOKUP t.store CurrHeap = SOME (Word cu) ∧
  FLOOKUP t.store TriggerGC = SOME (Word end) ∧ FLOOKUP t.store NextFree = SOME (Word next) ∧
  FLOOKUP t.store HeapLength = SOME (Word heap_length1) ⇒
  ∃end next heap_length1 cu.
    FLOOKUP s1.store CurrHeap = SOME (Word cu) ∧ FLOOKUP s1.store TriggerGC = SOME (Word end) ∧
    FLOOKUP s1.store NextFree = SOME (Word next) ∧ FLOOKUP s1.store HeapLength = SOME (Word heap_length1) -/
theorem alloc_store {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : word α) (names : spt Unit × spt Unit) (t : wordSem.state α β γ) (s1 : wordSem.state α β γ) (c : config) (cu : word α) («end» : word α) (next : word α) (heap_length1 : word α) :
    alloc k names t = (none, s1) ∧
        wordSem.state.gc_fun t = word_gc_fun c ∧
          FLOOKUP (wordSem.state.store t) CurrHeap = some (Word cu) ∧
            FLOOKUP (wordSem.state.store t) TriggerGC = some (Word «end») ∧
              FLOOKUP (wordSem.state.store t) NextFree = some (Word next) ∧
                FLOOKUP (wordSem.state.store t) HeapLength = some (Word heap_length1) →
      ∃ «end» next heap_length1 cu,
        FLOOKUP (wordSem.state.store s1) CurrHeap = some (Word cu) ∧
          FLOOKUP (wordSem.state.store s1) TriggerGC = some (Word «end») ∧
            FLOOKUP (wordSem.state.store s1) NextFree = some (Word next) ∧
              FLOOKUP (wordSem.state.store s1) HeapLength = some (Word heap_length1) := by
  hol4 ⟨⟩ (gvs [wordSem.alloc_def, AllCaseEqs, wordSem.gc_def]
  \\ rw_ []
  \\ gvs []
  \\ fs [wordSem.set_store_def, wordSem.enc_stack_def, wordSem.push_env_def, wordSem.pop_env_def, AllCaseEqs]
  \\ rpt (pairarg_tac
   \\ gvs [])
  \\ fs [word_gc_fun_def, AllCaseEqs]
  \\ Cases_on (c.gc_kind)
  \\ fs []
  \\ gvs [FUPDATE_LIST, FAPPLY_FUPDATE_THM, FLOOKUP_DEF, word_full_gc_def]
  \\ rpt (pairarg_tac
   \\ gvs [])
  \\ gvs [FUPDATE_LIST, FAPPLY_FUPDATE_THM, FLOOKUP_DEF, word_full_gc_def])

/- HOL4: alloc k (adjust_sets names) (t with locals := insert 1 w1 (insert 3 w2 t.locals)) = alloc k (adjust_sets names) t -/
theorem alloc_with_locals_1_3 {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (k : word α) (names : spt Unit) (w1 : word_loc α) (w2 : word_loc α) (t : wordSem.state α β γ) :
    alloc k (adjust_sets names) { t with locals := sptree.insert 1 w1 (sptree.insert 3 w2 (wordSem.state.locals t)) } =
      alloc k (adjust_sets names) t := by
  replayed

/- HOL4: cut_names s t = SOME x ⇒ wf x -/
theorem cut_names_imp_wf {α β : Type} [Nonempty α] [Nonempty β] (s : spt β) (t : spt α) (x : spt α) :
    cut_names s t = some x → wf x := by
  hol4 ⟨⟩ (rw_ [wordSem.cut_names_def]
  \\ rw_ [])

/- HOL4: cut_env (FST (adjust_sets names),insert 1 () (SND (adjust_sets names))) (insert 1 w t) =
  case cut_env (adjust_sets names) t of NONE => NONE | SOME v => SOME (insert 1 w v) -/
theorem cut_env_insert_1 {α : Type} [Nonempty α] (names : spt Unit) (w : α) (t : spt α) :
    wordSem.cut_env (Prod.fst (adjust_sets names), sptree.insert 1 () (Prod.snd (adjust_sets names)))
        (sptree.insert 1 w t) =
      match wordSem.cut_env (adjust_sets names) t with
      | none => none
      | some v => some (sptree.insert 1 w v) := by
  replayed_by_kernel

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧ get_var 1 t = SOME (Word w) ∧
  evaluate (AllocVar c limit names,t) = (q,r) ∧ limit < dimword (:α) DIV 8 ⇒
  (q = SOME NotEnoughSpace ⇒
   r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
   (c.gc_kind ≠ None ∧ w2n w DIV 2 < limit ∧ no_thunks_in_refs s.refs ⇒
    ∀roots2 dups n2 r2 s2.
      PERM roots2 (dups ++ toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
      set dups ⊆ set (toList x ++ FLAT (MAP extract_stack s.stack) ++ [the_global s.global]) ∧
      size_of s.limits roots2 s.refs LN = (n2,r2,s2) ⇒
      s.limits.heap_limit < n2 + (w2n w DIV 2 + 1))) ∧
  (q ≠ SOME NotEnoughSpace ⇒
   w2n w DIV 2 < limit ∧ state_rel c l1 l2 (s with <|locals := x; space := w2n w DIV 2 + 1|>) r NONE locs ∧
   FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ r.code = t.code ∧ r.code_buffer = t.code_buffer ∧
   r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem AllocVar_thm_gen {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (w : word α) (limit : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env names (dataSem.state.locals s) = some x ∧
          wordSem.get_var 1 t = some (Word w) ∧
            wordSem.evaluate (AllocVar c limit names, t) = (q, r) ∧ limit < dimword α / 8 →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                  w2n w / 2 < limit ∧ no_thunks_in_refs (dataSem.state.refs s) →
                ∀ (roots2 dups : List v) (n2 : Nat) (r2 : spt (ref v)) (s2 : spt Unit),
                  PERM roots2
                        (APPEND (APPEND (APPEND dups (toList x)) (FLAT (MAP extract_stack (dataSem.state.stack s))))
                          [the_global (dataSem.state.global s)]) ∧
                      SUBSET (LIST_TO_SET dups)
                          (LIST_TO_SET
                            (APPEND (APPEND (toList x) (FLAT (MAP extract_stack (dataSem.state.stack s))))
                              [the_global (dataSem.state.global s)])) ∧
                        size_of (dataSem.state.limits s) roots2 (dataSem.state.refs s) LN = (n2, r2, s2) →
                    limits.heap_limit (dataSem.state.limits s) < n2 + (w2n w / 2 + 1))) ∧
        (¬q = some NotEnoughSpace →
          w2n w / 2 < limit ∧
            state_rel c l1 l2 { s with locals := x, space := w2n w / 2 + 1 } r none locs ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_env names s.locals = SOME x ∧ get_var 1 t = SOME (Word w) ∧
  evaluate (AllocVar c limit names,t) = (q,r) ∧ limit < dimword (:α) DIV 8 ⇒
  (q = SOME NotEnoughSpace ⇒
   r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
   (c.gc_kind ≠ None ∧ w2n w DIV 2 < limit ∧ no_thunks_in_refs s.refs ⇒
    s.limits.heap_limit < size_of_heap (cut_locals names s) + w2n w DIV 2 + 1)) ∧
  (q ≠ SOME NotEnoughSpace ⇒
   w2n w DIV 2 < limit ∧ state_rel c l1 l2 (s with <|locals := x; space := w2n w DIV 2 + 1|>) r NONE locs ∧
   FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ r.code = t.code ∧ r.code_buffer = t.code_buffer ∧
   r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem AllocVar_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names : spt Unit) (x : spt v) (w : word α) (limit : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env names (dataSem.state.locals s) = some x ∧
          wordSem.get_var 1 t = some (Word w) ∧
            wordSem.evaluate (AllocVar c limit names, t) = (q, r) ∧ limit < dimword α / 8 →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                  w2n w / 2 < limit ∧ no_thunks_in_refs (dataSem.state.refs s) →
                limits.heap_limit (dataSem.state.limits s) < size_of_heap (cut_locals names s) + w2n w / 2 + 1)) ∧
        (¬q = some NotEnoughSpace →
          w2n w / 2 < limit ∧
            state_rel c l1 l2 { s with locals := x, space := w2n w / 2 + 1 } r none locs ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  replayed

/- HOL4: ∀c l1 l2 s t locs args x' xa vals i limit q r.
    state_rel c l1 l2 s t NONE locs ∧ cut_env (list_insert args x') s.locals = SOME xa ∧
    get_vars args s.locals = SOME vals ∧ get_var 1 t = SOME (Word (n2w (2 * i))) ∧ 2 * i < dimword (:α) ∧
    evaluate (AllocVar c limit (list_insert args x'),t) = (q,r) ∧ limit < dimword (:α) DIV 8 ⇒
    (q = SOME NotEnoughSpace ⇒
     r.ffi = s.ffi ∧ option_le r.stack_max s.stack_max ∧
     (c.gc_kind ≠ None ∧ i < limit ∧ no_thunks_in_refs s.refs ⇒
      s.limits.heap_limit < size_of_heap_args vals (cut_locals x' s) + (i + 1))) ∧
    (q ≠ SOME NotEnoughSpace ⇒
     i < limit ∧ state_rel c l1 l2 (s with <|locals := xa; space := i + 1|>) r NONE locs ∧
     FLOOKUP r.store (Temp 29w) = FLOOKUP t.store (Temp 29w) ∧ r.code = t.code ∧ r.code_buffer = t.code_buffer ∧
     r.data_buffer = t.data_buffer ∧ r.compile_oracle = t.compile_oracle ∧ q = NONE) -/
theorem AllocVar_thm_nary {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (args : List Nat) (x' : spt Unit) (xa : spt v) (vals : List v) (i : Nat) (limit : Nat) (q : Option (wordSem.result α)) (r : wordSem.state α γ ffi) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.cut_env (list_insert args x') (dataSem.state.locals s) = some xa ∧
          dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
            wordSem.get_var 1 t = some (Word (n2w (2 * i))) ∧
              2 * i < dimword α ∧
                wordSem.evaluate (AllocVar c limit (list_insert args x'), t) = (q, r) ∧ limit < dimword α / 8 →
      (q = some NotEnoughSpace →
          wordSem.state.ffi r = dataSem.state.ffi s ∧
            option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧
                  i < limit ∧ no_thunks_in_refs (dataSem.state.refs s) →
                limits.heap_limit (dataSem.state.limits s) < size_of_heap_args vals (cut_locals x' s) + (i + 1))) ∧
        (¬q = some NotEnoughSpace →
          i < limit ∧
            state_rel c l1 l2 { s with locals := xa, space := i + 1 } r none locs ∧
              FLOOKUP (wordSem.state.store r) (Temp (n2w 29)) = FLOOKUP (wordSem.state.store t) (Temp (n2w 29)) ∧
                wordSem.state.code r = wordSem.state.code t ∧
                  wordSem.state.code_buffer r = wordSem.state.code_buffer t ∧
                    wordSem.state.data_buffer r = wordSem.state.data_buffer t ∧
                      wordSem.state.compile_oracle r = wordSem.state.compile_oracle t ∧ q = none) := by
  replayed

/- HOL4: state_rel c r1 r2 s t x locs ⇒ state_rel c r1 r2 (s with space := 0) t x locs -/
theorem state_rel_with_clock_0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (r1 : Nat) (r2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (x : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c r1 r2 s t x locs → state_rel c r1 r2 { s with space := 0 } t x locs := by
  hol4 ⟨⟩ (fs [state_rel_thm]
  \\ rw_ []
  \\ fs [memory_rel_def]
  \\ asm_exists_tac
  \\ fs [])

/- HOL4: limit ≠ 0 ⇒
  word_heap other (heap_expand limit) c =
  SEP_EXISTS w1. one (other,w1) * word_heap (other + bytes_in_word) (heap_expand (limit − 1)) c -/
theorem word_heap_non_empty_limit {α β : Type} [Nonempty α] [Nonempty β] (limit : Nat) (other : word α) (c : config) :
    ¬limit = 0 →
      (word_heap other (heap_expand limit) c : (word α × word_loc β → Prop) → Prop) =
        SEP_EXISTS fun w1 =>
          STAR (one (other, w1)) (word_heap (word_add other bytes_in_word) (heap_expand (limit - (1 : Nat))) c) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ small_int (dimindex (:α)) 0 -/
theorem small_int_0 {α : Type} [Nonempty α] : good_dimindex α → small_int (dimindex α) (int_of_num 0) := by
  hol4 ⟨⟩ (fs [good_dimindex_def, small_int_def, dimword_def]
  \\ rw_ []
  \\ fs [])

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒ s.clock = t.clock -/
theorem state_rel_imp_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t none locs → dataSem.state.clock s = wordSem.state.clock t := by
  hol4 ⟨⟩ (fs [state_rel_def])

/- HOL4: (get_vars [] t = SOME [] ⇔ T) ∧ (get_vars (x::xs) t = SOME (y::ys) ⇔ get_var x t = SOME y ∧ get_vars xs t = SOME ys) -/
theorem get_vars_SOME_IFF_data {α : Type} [Nonempty α] (t : spt α) (x : Nat) (xs : List Nat) (y : α) (ys : List α) :
    (dataSem.get_vars [] t = some []) = True ∧
      (dataSem.get_vars (x :: xs) t = some (y :: ys)) = (dataSem.get_var x t = some y ∧ dataSem.get_vars xs t = some ys) := by
  hol4 ⟨⟩ (fs [dataSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: (get_vars [] t = SOME z ⇔ z = []) ∧
  (get_vars (x::xs) t = SOME z ⇔ ∃y ys. z = y::ys ∧ get_var x t = SOME y ∧ get_vars xs t = SOME ys) -/
theorem get_vars_SOME_IFF_data_eq {α : Type} [Nonempty α] (t : spt α) (z : List α) (x : Nat) (xs : List Nat) :
    (dataSem.get_vars [] t = some z) = (z = []) ∧
      (dataSem.get_vars (x :: xs) t = some z) =
        ∃ y ys, z = y :: ys ∧ dataSem.get_var x t = some y ∧ dataSem.get_vars xs t = some ys := by
  hol4 ⟨⟩ (Cases_on z
  \\ fs [get_vars_SOME_IFF_data]
  \\ fs [dataSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: (get_vars [] t = SOME [] ⇔ T) ∧ (get_vars (x::xs) t = SOME (y::ys) ⇔ get_var x t = SOME y ∧ get_vars xs t = SOME ys) -/
theorem get_vars_SOME_IFF {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state α β γ) (x : Nat) (xs : List Nat) (y : word_loc α) (ys : List (word_loc α)) :
    (wordSem.get_vars [] t = some []) = True ∧
      (wordSem.get_vars (x :: xs) t = some (y :: ys)) = (wordSem.get_var x t = some y ∧ wordSem.get_vars xs t = some ys) := by
  hol4 ⟨⟩ (fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: (get_vars [] t = SOME z ⇔ z = []) ∧
  (get_vars (x::xs) t = SOME z ⇔ ∃y ys. z = y::ys ∧ get_var x t = SOME y ∧ get_vars xs t = SOME ys) -/
theorem get_vars_SOME_IFF_eq {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state α β γ) (z : List (word_loc α)) (x : Nat) (xs : List Nat) :
    (wordSem.get_vars [] t = some z) = (z = []) ∧
      (wordSem.get_vars (x :: xs) t = some z) =
        ∃ y ys, z = y :: ys ∧ wordSem.get_var x t = some y ∧ wordSem.get_vars xs t = some ys := by
  hol4 ⟨⟩ (Cases_on z
  \\ fs [get_vars_SOME_IFF]
  \\ fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm (join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) ∧
  get_vars n ll = SOME x ∧ get_vars (MAP adjust_var n) t = SOME w ⇒
  memory_rel c be ts refs sp st m dm (ZIP (x,w) ++ join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) -/
theorem memory_rel_get_vars_IMP_lemma {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ll : spt v) (t : wordSem.state α γ ffi) (envs : List (v × word_loc α)) (n : List Nat) (x : List v) (w : List (word_loc α)) :
    memory_rel c be ts refs sp st m dm
          (APPEND (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll)))) envs) ∧
        dataSem.get_vars n ll = some x ∧ wordSem.get_vars (MAP adjust_var n) t = some w →
      memory_rel c be ts refs sp st m dm
        (APPEND (APPEND (ZIP (x, w)) (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll))))) envs) := by
  hol4 ⟨⟩ (fs [memory_rel_def]
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs []
  \\ rpt_drule word_ml_inv_get_vars_IMP_lemma
  \\ fs [])

/- HOL4: memory_rel c be ts s.refs sp st m dm (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) ∧
  get_vars n s.locals = SOME x ∧ get_vars (MAP adjust_var n) t = SOME w ⇒
  memory_rel c be ts s.refs sp st m dm
    (ZIP (x,w) ++ join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) -/
theorem memory_rel_get_vars_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (s : dataSem.state γ ffi) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (t : wordSem.state α γ ffi) (envs : List (v × word_loc α)) (n : List Nat) (x : List v) (w : List (word_loc α)) :
    memory_rel c be ts (dataSem.state.refs s) sp st m dm
          (APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) ∧
        dataSem.get_vars n (dataSem.state.locals s) = some x ∧ wordSem.get_vars (MAP adjust_var n) t = some w →
      memory_rel c be ts (dataSem.state.refs s) sp st m dm
        (APPEND
          (APPEND (ZIP (x, w))
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s))))))
          envs) := by
  hol4 ⟨⟩ (metis_tac [memory_rel_get_vars_IMP_lemma])

/- HOL4: ∀u ts t st sp s m envs dm c be y y'.
    memory_rel c be ts s.refs sp st m dm (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) ∧
    get_var u s.locals = SOME y ∧ get_var (adjust_var u) t = SOME y' ⇒
    memory_rel c be ts s.refs sp st m dm
      ((y,y')::(join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs)) -/
theorem memory_rel_get_var_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (u : Nat) (ts : Nat) (t : wordSem.state α γ ffi) (st : fmap store_name (word_loc α)) (sp : Nat) (s : dataSem.state γ ffi) (m : word α → word_loc α) (envs : List (v × word_loc α)) (dm : word α → Prop) (c : config) (be : Prop) (y : v) (y' : word_loc α) :
    memory_rel c be ts (dataSem.state.refs s) sp st m dm
          (APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) ∧
        dataSem.get_var u (dataSem.state.locals s) = some y ∧ wordSem.get_var (adjust_var u) t = some y' →
      memory_rel c be ts (dataSem.state.refs s) sp st m dm
        ((y, y') ::
          APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) := by
  replayed

/- HOL4: state_rel c l1 l2 x t NONE locs ⇒
  (∃md. lookup RefByte_location t.code = SOME (4,RefByte_code c,md)) ∧
  (∃md. lookup RefArray_location t.code = SOME (3,RefArray_code c,md)) ∧
  (∃md. lookup FromList_location t.code = SOME (4,FromList_code c,md)) ∧
  (∃md. lookup Replicate_location t.code = SOME (5,Replicate_code c,md)) ∧
  (∃md. lookup AnyArith_location t.code = SOME (4,AnyArith_code c,md)) ∧
  (∃md. lookup Add_location t.code = SOME (3,Add_code,md)) ∧ (∃md. lookup Sub_location t.code = SOME (3,Sub_code,md)) ∧
  (∃md. lookup Mul_location t.code = SOME (3,Mul_code,md)) ∧ (∃md. lookup Div_location t.code = SOME (3,Div_code,md)) ∧
  ∃md. lookup Mod_location t.code = SOME (3,Mod_code,md) -/
theorem lookup_RefByte_location {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (x : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 x t none locs →
      (∃ md, lookup RefByte_location (wordSem.state.code t) = some (4, RefByte_code c, md)) ∧
        (∃ md, lookup RefArray_location (wordSem.state.code t) = some (3, RefArray_code c, md)) ∧
          (∃ md, lookup FromList_location (wordSem.state.code t) = some (4, FromList_code c, md)) ∧
            (∃ md, lookup Replicate_location (wordSem.state.code t) = some (5, Replicate_code c, md)) ∧
              (∃ md, lookup AnyArith_location (wordSem.state.code t) = some (4, AnyArith_code c, md)) ∧
                (∃ md, lookup Add_location (wordSem.state.code t) = some (3, Add_code, md)) ∧
                  (∃ md, lookup Sub_location (wordSem.state.code t) = some (3, Sub_code, md)) ∧
                    (∃ md, lookup Mul_location (wordSem.state.code t) = some (3, Mul_code, md)) ∧
                      (∃ md, lookup Div_location (wordSem.state.code t) = some (3, Div_code, md)) ∧
                        ∃ md, lookup Mod_location (wordSem.state.code t) = some (3, Mod_code, md) := by
  hol4 ⟨⟩ (fs [state_rel_def, code_rel_def, stubs_md_def, stubs_def, MAP_MAP_o, o_DEF])

/- HOL4: memory_rel c be ts refs sp st m dm ([(x,w)] ++ join_env d (toAList (inter l (adjust_set d))) ++ xs) ⇒
  memory_rel c be ts refs sp st m dm
    (join_env (insert dest x d) (toAList (inter (insert (adjust_var dest) w l) (adjust_set (insert dest x d)))) ++ xs) -/
theorem memory_rel_insert {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (x : v) (w : word_loc α) (d : spt v) (l : spt (word_loc α)) (xs : List (v × word_loc α)) (dest : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND (APPEND [(x, w)] (join_env d (toAList (inter l (adjust_set d))))) xs) →
      memory_rel c be ts refs sp st m dm
        (APPEND
          (join_env (sptree.insert dest x d)
            (toAList (inter (sptree.insert (adjust_var dest) w l) (adjust_set (sptree.insert dest x d)))))
          xs) := by
  hol4 ⟨⟩ (fs [memory_rel_def]
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs []
  \\ match_mp_tac word_ml_inv_insert
  \\ fs [])

/- HOL4: state_rel c l1 l2 (call_env xs ss s) (call_env ys ss t) NONE locs ∧ n < dimword (:α) DIV 8 ∧ LENGTH ys = LENGTH xs + 1 ⇒
  state_rel c l1 l2 (call_env (xs ++ [Number (&n)]) ss s) (call_env (ys ++ [Word (n2w (2 * n))]) ss t) NONE locs -/
theorem state_rel_IMP_Number_arg {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (xs : List v) (ss : Option Nat) (s : dataSem.state β γ) (ys : List (word_loc α)) (t : wordSem.state α β γ) (locs : List (Nat × Nat)) (n : Nat) :
    state_rel c l1 l2 (dataSem.call_env xs ss s) (wordSem.call_env ys ss t) none locs ∧
        n < dimword α / 8 ∧ LENGTH ys = LENGTH xs + 1 →
      state_rel c l1 l2 (dataSem.call_env (APPEND xs [v.Number (int_of_num n)]) ss s)
        (wordSem.call_env (APPEND ys [Word (n2w (2 * n))]) ss t) none locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ cut_state_opt names_opt s = SOME x ⇒ state_rel c l1 l2 x t NONE locs -/
theorem state_rel_cut_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) :
    state_rel c l1 l2 s t none locs ∧ cut_state_opt names_opt s = some x → state_rel c l1 l2 x t none locs := by
  hol4 ⟨⟩ (Cases_on names_opt
  \\ fs [dataSem.cut_state_opt_def]
  >- (rw_ []
   \\ fs [])
  \\ fs [dataSem.cut_state_def]
  \\ every_case_tac
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ imp_res_tac state_rel_cut_env)

/- HOL4: get_vars [x1] s = SOME [v1] ⇒ get_var x1 s = SOME v1 -/
theorem get_vars_1_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x1 : Nat) (s : wordSem.state α β γ) (v1 : word_loc α) :
    wordSem.get_vars [x1] s = some [v1] → wordSem.get_var x1 s = some v1 := by
  hol4 ⟨⟩ (fs [wordSem.get_vars_def, AllCaseEqs])

/- HOL4: get_vars [x1; x2] s = SOME [v1; v2] ⇒ get_var x1 s = SOME v1 ∧ get_var x2 s = SOME v2 -/
theorem get_vars_2_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x1 : Nat) (x2 : Nat) (s : wordSem.state α β γ) (v1 : word_loc α) (v2 : word_loc α) :
    wordSem.get_vars [x1, x2] s = some [v1, v2] → wordSem.get_var x1 s = some v1 ∧ wordSem.get_var x2 s = some v2 := by
  hol4 ⟨⟩ (fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: get_vars [x1; x2; x3] s = SOME [v1; v2; v3] ⇒ get_var x1 s = SOME v1 ∧ get_var x2 s = SOME v2 ∧ get_var x3 s = SOME v3 -/
theorem get_vars_3_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x1 : Nat) (x2 : Nat) (x3 : Nat) (s : wordSem.state α β γ) (v1 : word_loc α) (v2 : word_loc α) (v3 : word_loc α) :
    wordSem.get_vars [x1, x2, x3] s = some [v1, v2, v3] →
      wordSem.get_var x1 s = some v1 ∧ wordSem.get_var x2 s = some v2 ∧ wordSem.get_var x3 s = some v3 := by
  hol4 ⟨⟩ (fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: ∀k. ODD k ⇒
      inter (insert (adjust_var dest) w (insert k v s)) (adjust_set t) =
      inter (insert (adjust_var dest) w s) (adjust_set t) -/
theorem inter_insert_ODD_adjust_set {α β : Type} [Nonempty α] [Nonempty β] (dest : Nat) (w : α) (v : α) (s : spt α) (t : spt β) (k : Nat) :
    ODD k →
      inter (sptree.insert (adjust_var dest) w (sptree.insert k v s)) (adjust_set t) =
        inter (sptree.insert (adjust_var dest) w s) (adjust_set t) := by
  hol4 ⟨k⟩ (fs [spt_eq_thm, wf_inter, lookup_inter_alt, lookup_insert]
  \\ rw_ []
  \\ rw_ []
  \\ fs []
  \\ imp_res_tac domain_adjust_set_EVEN
  \\ fs [EVEN_ODD])

/- HOL4: ∀k. ODD k ⇒ inter (insert k v s) (adjust_set t) = inter s (adjust_set t) -/
theorem inter_insert_ODD_adjust_set_alt {α β : Type} [Nonempty α] [Nonempty β] (v : α) (s : spt α) (t : spt β) (k : Nat) :
    ODD k → inter (sptree.insert k v s) (adjust_set t) = inter s (adjust_set t) := by
  hol4 ⟨k⟩ (fs [spt_eq_thm, wf_inter, lookup_inter_alt, lookup_insert]
  \\ rw_ []
  \\ rw_ []
  \\ fs []
  \\ imp_res_tac domain_adjust_set_EVEN
  \\ fs [EVEN_ODD])

/- HOL4: ∀k. ODD k ⇒ inter (delete k s) (adjust_set t) = inter s (adjust_set t) -/
theorem inter_delete_ODD_adjust_set_alt {α β : Type} [Nonempty α] [Nonempty β] (s : spt α) (t : spt β) (k : Nat) :
    ODD k → inter (delete k s) (adjust_set t) = inter s (adjust_set t) := by
  hol4 ⟨k⟩ (fs [spt_eq_thm, wf_inter, lookup_inter_alt, lookup_delete]
  \\ rw_ []
  \\ rw_ []
  \\ fs []
  \\ imp_res_tac domain_adjust_set_EVEN
  \\ fs [EVEN_ODD])

/- HOL4: ∀xs. get_vars xs (t with termdep := t.termdep − 1) = get_vars xs t -/
theorem get_vars_termdep {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state α β γ) (xs : List Nat) :
    wordSem.get_vars xs { t with termdep := wordSem.state.termdep t - 1 } = wordSem.get_vars xs t := by
  hol4 ⟨xs⟩ (Induct
  \\ EVAL_TAC
  \\ rw_ []
  \\ every_case_tac
  \\ fs [])
attribute [hol_ss] get_vars_termdep

/- HOL4: ODD n ⇒ join_env_locals sl (insert n v ls) = join_env_locals sl ls -/
theorem join_env_locals_insert_odd {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (sl : spt α) (v : β) (ls : spt β) :
    ODD n → join_env_locals sl (sptree.insert n v ls) = join_env_locals sl ls := by
  hol4 ⟨⟩ (rw_ [join_env_locals_def, inter_insert_ODD_adjust_set_alt])
attribute [hol_ss] join_env_locals_insert_odd

/- HOL4: ODD n ⇒
  join_env_locals sl (insert (adjust_var dest) w (insert n v ls)) = join_env_locals sl (insert (adjust_var dest) w ls) -/
theorem join_env_locals_insert_dest_odd {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (sl : spt α) (dest : Nat) (w : β) (v : β) (ls : spt β) :
    ODD n →
      join_env_locals sl (sptree.insert (adjust_var dest) w (sptree.insert n v ls)) =
        join_env_locals sl (sptree.insert (adjust_var dest) w ls) := by
  hol4 ⟨⟩ (rw_ [join_env_locals_def, inter_insert_ODD_adjust_set])
attribute [hol_ss] join_env_locals_insert_dest_odd

/- HOL4: MustTerminate_limit (:α) ≠ 0 -/
theorem MustTerminate_limit_NOT_0 {α : Type} [Nonempty α] : ¬MustTerminate_limit α = 0 := by
  hol4 ⟨⟩ (rewrite_tac [wordSem.MustTerminate_limit_def]
  \\ fs [dimword_def])
attribute [hol_ss] MustTerminate_limit_NOT_0

/- HOL4: memory_rel c be ts refs sp st⟨Temp i ↦ w⟩ m dm vars ⇔ memory_rel c be ts refs sp st m dm vars -/
theorem memory_rel_Temp {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (i : word (Fin 5)) (w : word_loc α) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp (FUPDATE st (Temp i, w)) m dm vars = memory_rel c be ts refs sp st m dm vars := by
  hol4 ⟨⟩ (fs [memory_rel_def, heap_in_memory_store_def, FLOOKUP_UPDATE])
attribute [hol_ss] memory_rel_Temp

/- HOL4: adjust_var a2 ≠ 15 -/
theorem adjust_var_not_15 (a2 : Nat) : ¬adjust_var a2 = 15 := by
  replayed
attribute [hol_ss] adjust_var_not_15

/- HOL4: get_vars [n] t = SOME x ⇔ ∃x1. get_vars [n] t = SOME [x1] ∧ x = [x1] -/
theorem get_vars_sing {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (t : wordSem.state α β γ) (x : List (word_loc α)) :
    (wordSem.get_vars [n] t = some x) = ∃ x1, wordSem.get_vars [n] t = some [x1] ∧ x = [x1] := by
  hol4 ⟨⟩ (fs [wordSem.get_vars_def]
  \\ every_case_tac
  \\ fs []
  \\ eq_tac
  \\ fs [])

/- HOL4: ∀x1 ts t sp1 sp s refs n1 limit heap gens envs c be a x1'.
    word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
      (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs) ∧ get_var n1 s.locals = SOME x1 ∧
    get_var (adjust_var n1) t = SOME x1' ⇒
    word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
      ((x1,x1')::(join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++ envs)) -/
theorem word_ml_inv_get_var_IMP_2 {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (x1 : v) (ts : Nat) (t : wordSem.state α δ ε) (sp1 : Nat) (sp : Nat) (s : dataSem.state β γ) (refs : spt (ref v)) (n1 : Nat) (limit : Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (gens : gen_state) (envs : List (v × word_loc α)) (c : config) (be : Prop) (a : Nat) (x1' : word_loc α) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
          (APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) ∧
        dataSem.get_var n1 (dataSem.state.locals s) = some x1 ∧ wordSem.get_var (adjust_var n1) t = some x1' →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs
        ((x1, x1') ::
          APPEND
            (join_env (dataSem.state.locals s)
              (toAList (inter (wordSem.state.locals t) (adjust_set (dataSem.state.locals s)))))
            envs) := by
  replayed

/- HOL4: state_rel c l1 l2 s t vs locs ⇒ arch_width_bits c.arch_width = dimindex (:α) -/
theorem state_rel_arch_width {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (vs : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t vs locs → arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [state_rel_def, memory_rel_def, heap_in_memory_store_def])

end data_to_word_gcProof
