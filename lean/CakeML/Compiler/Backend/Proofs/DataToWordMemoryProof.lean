import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.Numerals
import CakeML.Replay.MemoryProofs60
import CakeML.Replay.ReplayedByKernel
import CakeML.Aux.M18PartG.Memory
import CakeML.Aux.M18PartK.ByteArray
import CakeML.Aux.M18PartL.Bignum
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
hol4_ancestors «multiword» «alignment» «While» «labSem» «set_sep» «int_bitwise» «copying_gc» «word_gcFunctions» «gc_combined» «gc_shared» «data_to_word» «wordSem» «dataProps» «dataSem» «labLang» «targetSem» «word_simpProof» «gen_gc_partial» «integer_word» «words» «finite_map» «word_bignum» «word_to_word» «dataLang» «wordLang» «asm» «word_depth» «backend_common» «mllist» «misc» «fpSem» «ffi» «lprefix_lub» «machine_ieee» «backendProps» «semanticsProps» «bvlSem» «data_space» «data_live» «data_simp» «asmProps» «evaluateProps» «lab_to_target» «alist» «word_simp» «wordProps» «gen_gc» «mc_multiword» «word_inst» «word_copy» «word_unreach» «word_cse» «word_remove» «word_alloc» «closLang» «qualified» «stackLang» «integer» «ast» «mlstring» «sptree» «mergesort» «sorting» «indexedLists» «toto» «string» «bit» «comparison» «relation» «pair» «option» «llist» «rich_list» «pred_set» «list» «container» «combin» «byte» «bag» «bitstring» «arithmetic» «blast» «address» «path» «res_quan» «semanticPrimitives» «typeSound» «semantics» «evaluate» «clos_to_bvl» «closSem» «bvl» «asmSem» «semanticPrimitivesProps» «namespaceProps» «namespace» «lab_filter» «wordConvs» «reg_alloc» «balanced_map» «linear_scan» «typeSoundInvariants» «typeSysProps» «weakening» «typeSystem» «primSemEnv» «primTypes» «cmlPtreeConversion» «lexer_fun» «bvl_jump» «clos_mti» «clos_call» «clos_known» «clos_number» «clos_annotate» «flatLang» «ml_monadBase» «state_transformer» «tokenUtils» «gram» «ASCIInumbers» «tokens» «location» «db_vars» «clos_op» «clos_fvs» «clos_letop» «clos_ticks» «grammar»
hol4_simps «db_vars».«mk_Union_Empty» «db_vars».«has_var_def» «db_vars».«has_var_mk_Union» «db_vars».«has_var_list_mk_Union» «db_vars».«has_var_vars_flatten» «gram».«isLongModidT_def» «tokenUtils».«isInt_def» «tokenUtils».«isString_def» «tokenUtils».«isAlphaT_def» «tokenUtils».«isSymbolT_def» «tokenUtils».«isAlphaSym_def» «tokenUtils».«isTyvarT_def» «tokenUtils».«isWhitespaceT_def» «tokenUtils».«isCharT_def» «tokenUtils».«isWordT_def» «tokenUtils».«isLongidT_def» «tokenUtils».«destLongidT_def» «tokenUtils».«destLongidT_EQ_SOME» «tokenUtils».«destTyvarPT_def» «tokenUtils».«destLf_def» «tokenUtils».«destTOK_def» «tokenUtils».«destAlphaT_def» «tokenUtils».«destAlphaT_EQ_SOME» «tokenUtils».«destSymbolT_def» «tokenUtils».«destSymbolT_EQ_SOME» «tokenUtils».«destIntT_def» «tokenUtils».«destCharT_def» «tokenUtils».«destStringT_def» «tokenUtils».«destWordT_def» «tokenUtils».«destFFIT_def» «tokenUtils».«destREPLIDT_def» «flatLang».«encode_ctor_tag_small» «clos_annotate».«HD_shift» «clos_known».«merge_def» «clos_mti».«compile_nil» «lexer_fun».«read_while_EMPTY» «cmlPtreeConversion».«destFFIop_def» «cmlPtreeConversion».«ptree_ModPath_LongidT» «typeSystem».«t_of_def» «typeSystem».«supported_test_def» «typeSystem».«supported_arith_def» «typeSystem».«supported_conversion_def» «weakening».«weak_ns_mods_refl» «typeSysProps».«unchanged_tenv» «typeSysProps».«union_decls_assoc» «typeSysProps».«union_decls_mods» «typeSysProps».«union_decls_empty» «typeSysProps».«extend_dec_tenv_assoc» «typeSysProps».«tenv_val_ok_nsEmpty» «typeSysProps».«tenv_ctor_ok_nsEmpty» «typeSysProps».«tenv_abbrev_ok_nsEmpty» «typeSysProps».«tenv_ok_empty» «typeSysProps».«tenv_ctor_ok_merge» «typeSysProps».«bind_tvar_rewrites» «typeSysProps».«bind_tvar0» «typeSysProps».«num_tvs_bind_var_list» «typeSysProps».«num_tvs_db_merge» «typeSysProps».«num_tvs_deBruijn_subst_tenvE» «typeSysProps».«type_ds_empty» «typeSysProps».«type_ds_sing» «typeSysProps».«type_prog_empty» «typeSysProps».«type_prog_sing» «typeSysProps».«tenv_names_def» «wordConvs».«labels_rel_refl» «wordConvs».«get_code_labels_def» «wordConvs».«good_handlers_def» «namespaceProps».«mk_id_11» «namespaceProps».«id_to_mods_mk_id» «namespaceProps».«id_to_namemods_mk_id» «namespaceProps».«nsLookup_nsEmpty» «namespaceProps».«nsLookupMod_nsEmpty» «namespaceProps».«nsOpen_nil» «namespaceProps».«nsOpen_cons» «namespaceProps».«nsAppend_nsEmpty» «namespaceProps».«alist_to_ns_nil» «namespaceProps».«nsSub_nsEmpty» «namespaceProps».«nsAll_nsEmpty» «namespaceProps».«nsAll2_nsEmpty» «namespaceProps».«nsDom_nsEmpty» «namespaceProps».«nsDomMod_nsEmpty» «namespaceProps».«nsMap_nsEmpty» «namespaceProps».«nsBind_nsEmpty» «namespaceProps».«alist_to_ns_cons» «namespaceProps».«nsAppend_nsBind» «namespaceProps».«nsAppend_alist_to_ns» «namespaceProps».«nsAppend_assoc» «namespaceProps».«nsLookup_nsBind» «namespaceProps».«nsAppend_nsSing» «namespaceProps».«nsLookup_nsSing» «namespaceProps».«nsAll_nsSing» «namespaceProps».«nsAll2_nsSing» «namespaceProps».«nsMap_nsSing» «namespaceProps».«nsLookupMod_nsSing» «namespaceProps».«nsBind_11» «namespaceProps».«nsDom_nsBind» «namespaceProps».«nsDom_nsSing» «namespaceProps».«nsDomMod_nsBind» «namespaceProps».«nsDomMod_nsSing» «namespaceProps».«nsLookupMod_alist_to_ns» «namespaceProps».«alist_to_ns_11» «namespaceProps».«nsDom_alist_to_ns» «namespaceProps».«nsLookup_nsLift_append» «namespaceProps».«nsDom_nsAppend_alist» «namespaceProps».«eALL_T» «namespaceProps».«nsAll_nsLift» «namespaceProps».«nsAll2_nsLift» «namespaceProps».«nsMap_alist_to_ns» «namespaceProps».«nsMap_I» «namespaceProps».«nsDomMod_alist_to_ns» «semanticPrimitivesProps».«with_same_v» «semanticPrimitivesProps».«unchanged_env» «semanticPrimitivesProps».«Boolv_11» «semanticPrimitivesProps».«extend_dec_env_assoc» «semanticPrimitivesProps».«shift_lookup_def» «semanticPrimitivesProps».«do_shift_def» «semanticPrimitivesProps».«do_word_op_def» «semanticPrimitivesProps».«do_word_to_int_def» «semanticPrimitivesProps».«do_word_from_int_def» «semanticPrimitivesProps».«lit_same_type_refl» «semanticPrimitivesProps».«map_error_result_def» «semanticPrimitivesProps».«map_error_result_Rtype_error» «semanticPrimitivesProps».«map_error_result_I» «semanticPrimitivesProps».«map_result_def» «semanticPrimitivesProps».«map_result_Rval» «semanticPrimitivesProps».«map_result_Rerr» «semanticPrimitivesProps».«exc_rel_def» «semanticPrimitivesProps».«exc_rel_raise1» «semanticPrimitivesProps».«exc_rel_raise2» «semanticPrimitivesProps».«exc_rel_type_error1» «semanticPrimitivesProps».«exc_rel_type_error2» «semanticPrimitivesProps».«exc_rel_refl» «semanticPrimitivesProps».«result_rel_def» «semanticPrimitivesProps».«result_rel_Rval» «semanticPrimitivesProps».«result_rel_Rerr1» «semanticPrimitivesProps».«result_rel_Rerr2» «semanticPrimitivesProps».«result_rel_refl» «semanticPrimitivesProps».«every_error_result_def» «semanticPrimitivesProps».«every_result_def» «semanticPrimitivesProps».«map_sv_def» «semanticPrimitivesProps».«dest_Refv_def» «semanticPrimitivesProps».«is_Refv_def» «semanticPrimitivesProps».«sv_every_def» «semanticPrimitivesProps».«sv_rel_def» «semanticPrimitivesProps».«sv_rel_refl» «semanticPrimitivesProps».«store_v_vs_def» «semanticPrimitivesProps».«map_match_def» «semanticPrimitivesProps».«ctors_of_tdef_def» «semanticPrimitivesProps».«ctors_of_dec_def» «semanticPrimitivesProps».«FV_def» «semanticPrimitivesProps».«FV_dec_def» «semanticPrimitivesProps».«nat_to_v_11» «closSem».«opw_lookup_def» «closSem».«exp_alt_size_def» «closSem».«exp3_alt_size» «closSem».«evaluate_app_NIL» «clos_to_bvl».«partial_app_tag_neq_closure_tag» «clos_to_bvl».«clos_tag_shift_nil_tag» «clos_to_bvl».«clos_tag_shift_cons_tag» «clos_to_bvl».«compile_op_def» «clos_to_bvl».«mk_const_def» «clos_to_bvl».«mk_label_def» «clos_to_bvl».«mk_el_def» «evaluate».«list_result_def» «typeSound».«v_unchanged» «semanticPrimitives».«one_con_check_def» «semanticPrimitives».«dest_Litv_def» «semanticPrimitives».«the_Litv_IntLit_def» «semanticPrimitives».«the_Litv_Word8_def» «semanticPrimitives».«the_Litv_Word64_def» «semanticPrimitives».«the_Litv_Float64_def» «semanticPrimitives».«the_Litv_Char_def» «semanticPrimitives».«the_Boolv_def» «semanticPrimitives».«num_cmp_def» «semanticPrimitives».«int_cmp_def» «semanticPrimitives».«str_cmp_def» «mlstring».«strlen_def» «mlstring».«strsub_def» «mlstring».«concat_nil» «mlstring».«explode_aux_def» «mlstring».«explode_thm» «mlstring».«explode_implode» «mlstring».«implode_explode» «mlstring».«explode_11» «mlstring».«LENGTH_explode» «mlstring».«strlen_implode» «mlstring».«substring_full» «mlstring».«strcat_assoc» «mlstring».«strcat_nil» «mlstring».«mlstring_common_prefix» «mlstring».«mlstring_common_char_prefix» «mlstring».«mlstring_common_suffix» «mlstring».«explode_strcat» «mlstring».«strlen_strcat» «mlstring».«explode_toString» «mlstring».«strlen_toString» «mlstring».«substring_0» «mlstring».«ALL_DISTINCT_MAP_implode» «mlstring».«ALL_DISTINCT_MAP_explode» «mlstring».«concat_sing» «mlstring».«char_to_word8_def» «mlstring».«word8_to_char_def» «ast».«every_exp_def» «word_alloc».«apply_nummap_key_def» «word_alloc».«apply_colour_exp_def» «word_alloc».«apply_colour_imm_def» «word_alloc».«apply_colour_inst_def» «word_alloc».«apply_colour_def» «wordProps».«state_const» «wordProps».«PAIR_MAP_EQ_PAIR» «wordProps».«OPTION_CASE_OPTION_MAP» «wordProps».«get_var_with_const» «wordProps».«get_vars_with_const» «wordProps».«set_var_const» «wordProps».«set_var_with_const» «wordProps».«unset_var_const» «wordProps».«unset_var_with_const» «wordProps».«set_vars_const» «wordProps».«set_vars_with_const» «wordProps».«get_store_with_const» «wordProps».«set_store_const» «wordProps».«set_store_with_const» «wordProps».«push_env_const» «wordProps».«push_env_with_const» «wordProps».«pop_env_with_const» «wordProps».«call_env_const» «wordProps».«call_env_with_const» «wordProps».«flush_state_const» «wordProps».«flush_state_with_const» «wordProps».«has_space_with_const» «wordProps».«gc_with_const» «wordProps».«alloc_with_const» «wordProps».«get_fp_var_with_const» «wordProps».«set_fp_var_const» «wordProps».«set_fp_var_with_const» «wordProps».«mem_load_with_const» «wordProps».«mem_store_with_const» «wordProps».«word_exp_with_const» «wordProps».«assign_with_const» «wordProps».«inst_with_const» «wordProps».«jump_exc_with_const» «wordProps».«get_var_imm_with_const» «wordProps».«dec_clock_const» «wordProps».«sh_mem_set_var_with_const» «wordProps».«sh_mem_load_with_const» «wordProps».«sh_mem_load_byte_with_const» «wordProps».«sh_mem_load16_with_const» «wordProps».«sh_mem_load32_with_const» «wordProps».«sh_mem_store_with_const» «wordProps».«sh_mem_store_byte_with_const» «wordProps».«sh_mem_store16_with_const» «wordProps».«sh_mem_store32_with_const» «wordProps».«share_inst_with_const» «wordProps».«cut_state_with_const» «wordProps».«get_var_set_store» «wordProps».«get_var_set_fp_var» «wordProps».«with_locals_same_clock» «wordProps».«epoch_append_not_nil» «wordProps».«epoch_append_SING» «wordProps».«epoch_append_LENGTH» «wordProps».«shift_seq_0» «wordProps».«with_same_compile_oracle» «wordProps».«drop_trace_NIL_epoch» «wordProps».«drop_trace_new_epoch» «wordProps».«ptr_eq_trace_not_nil» «wordProps».«ptr_eq_trace_LENGTH_NOT_0» «wordProps».«trace_agrees_NIL» «wordProps».«ptr_eq_trace_prefix_refl» «wordProps».«ptr_eq_trace_prefix_NIL» «wordProps».«ptr_eq_trace_prefix_NIL_epoch» «wordProps».«ptr_eq_epochs_LENGTH» «wordProps».«inc_clock_0» «wordProps».«inc_clock_inc_clock» «wordProps».«word_cmp_Word_Word» «word_simp».«all_names_def» «lab_to_target».«compile_shmem_def» «lab_to_target».«sec_ok_light_def» «lab_to_target».«zero_labs_acc_of_def» «evaluateProps».«no_ptr_eq_def» «evaluateProps».«dest_IO_event_def» «evaluateProps».«io_events_mono_refl» «evaluateProps».«list_result_eq_Rval» «evaluateProps».«list_result_eq_Rerr» «evaluateProps».«result_rel_list_result» «evaluateProps».«evaluate_nil» «evaluateProps».«evaluate_decs_nil» «evaluateProps».«do_eval_NONE» «asmProps».«upd_pc_simps» «asmProps».«binop_upd_consts» «asmProps».«arith_upd_consts» «asmProps».«fp_upd_consts» «asmProps».«asm_consts» «bvlSem».«do_cmp_def» «bvlSem».«bvl_do_app_Ref» «bvlSem».«bvl_do_app_Cons» «backendProps».«SND_pure_co» «backendProps».«FST_pure_co» «backendProps».«option_le_def» «backendProps».«option_le_refl» «backendProps».«option_le_SOME_0» «misc».«append_thm» «misc».«SmartAppend_def» «misc».«append_SmartAppend» «misc».«MAP_FST_I_PAIR_MAP» «misc».«MAX_LIST_APPEND» «misc».«MAX_LIST_SNOC» «misc».«max3_def» «misc».«domain_nat_set_from_list» «misc».«find_index_ALL_DISTINCT_EL» «misc».«EVERY2_RC_same» «misc».«I_PERMUTES» «misc».«FUN_FMAP_FAPPLY_FEMPTY_FAPPLY» «misc».«LESS_1» «misc».«num_from_hex_string_num_to_hex_string» «misc».«MAPi_ID» «misc».«OPT_MMAP_SOME» «misc».«CHR_w2n_n2w_ORD_simp» «misc».«n2w_ORD_CHR_w2n_simp» «misc».«FIELDS_NEQ_NIL» «misc».«splitlines_nil» «misc».«splitlines_eq_nil» «misc».«plus_0_I» «misc».«OPTION_MAP_I» «misc».«is_subseq_refl» «misc».«is_subseq_nil» «misc».«EVEN_make_even» «misc».«v2w_32_F» «misc».«v2w_32_T» «misc».«fmap_update_def» «mllist».«sort_MEM» «mllist».«sort_LENGTH» «mllist».«sort_set» «asm».«is_load_def» «wordLang».«cutsets_max_def» «gen_gc_partial».«has_old_ptr_simp» «gen_gc_partial».«heap_length_to_gen_heap_list» «gen_gc_partial».«el_length_not_zero» «gen_gc_partial».«heap_restrict_NIL» «gen_gc_partial».«to_gen_heap_NIL» «gen_gc_partial».«to_gen_heap_list_NIL» «gen_gc_partial».«f_old_ptrs_finite» «gen_gc_partial».«f_old_ptrs_finite_open» «gen_gc_partial».«isSomeDataElement_to_gen_heap_list» «gen_gc_partial».«heap_length_to_gen_heap_element» «gen_gc_partial».«isSomeDataElement_heap_lookup_heap_expand» «gen_gc_partial».«el_length_to_gen_heap_element» «word_simpProof».«evaluate_drop_consts» «labLang».«Section_num_def» «labLang».«Section_lines_def» «labLang».«Section_metadata_def» «dataSem».«do_cmp_def» «dataSem».«lim_safe_part_def» «dataSem».«lim_safe_def» «dataSem».«do_lim_safe» «dataSem».«install_sfs_def» «dataSem».«set_vars_clock» «dataProps».«OPTION_MAP2_ADD_SOME_0» «dataProps».«OPTION_MAP2_MAX_CANCEL» «dataProps».«OPTION_MAP2_NONE» «dataProps».«the_NONE» «dataProps».«initial_state_simp» «dataProps».«initial_state_with_simp» «dataProps».«lim_safe_eq» «dataProps».«do_stack_const» «dataProps».«Boolv_11» «dataProps».«s_peak_heap» «dataProps».«FUNPOW_dec_clock_code» «dataProps».«set_var_const» «dataProps».«set_vars_const» «dataProps».«set_vars_with_const» «dataProps».«call_env_const» «dataProps».«push_env_const» «dataProps».«with_same_clock» «dataProps».«dec_clock_const» «dataProps».«add_space_const» «dataProps».«get_code_labels_def» «wordSem».«is_word_def» «wordSem».«get_word_def» «wordSem».«bad_fun_return_def» «wordSem».«cont_loop_def» «wordSem».«exit_loop_def» «data_to_word».«lookup_word_op_def» «gc_shared».«heap_length_NIL» «gc_shared».«heap_split_0» «word_gcFunctions».«shift_length_has_fp_ops» «word_gcFunctions».«word_gc_fun_assum_has_fp_ops» «word_gcFunctions».«word_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_has_fp_ops» «word_gcFunctions».«word_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_list_has_fp_ops» «word_gcFunctions».«word_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_roots_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_roots_has_fp_ops» «word_gcFunctions».«word_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_data_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_refs_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_move_ref_list_has_fp_ops» «word_gcFunctions».«word_gen_gc_move_loop_has_fp_ops» «word_gcFunctions».«word_full_gc_has_fp_ops» «word_gcFunctions».«word_gen_gc_partial_full_has_fp_ops» «word_gcFunctions».«word_gen_gc_has_fp_ops» «word_gcFunctions».«glob_real_has_fp_ops» «word_gcFunctions».«word_gc_fun_has_fp_ops» «labSem».«is_Label_def» «labSem».«reg_imm_def» «labSem».«arith_upd_def» «labSem».«fp_upd_def» «labSem».«mem_op_def» «labSem».«asm_inst_def»
hol4_add_simps «sptree».«domain_def» «sptree».«map_def» «sptree».«size_def» «dropWhile_def» «mapPartial_def» «OPTION_GUARD_def» «OPTION_CHOICE_def» «OPT_MMAP_def» «MAP2_DEF» «SUM_ALL_def» «NULL_DEF» «EVERY_DEF» «EXISTS_DEF»
set_option hol4.v2 true
set_option hol4.v3 true
set_option hol4.v4 true
set_option Elab.async false  -- the commands keep notes about the proof they are in
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace data_to_word_memoryProof
open HOL
open asm (Arch32 arch_width arch_width_bits cmp word_cmp)
open ast (Evaluated NotEvaluated opb thunk_mode)
open backend_common (cons_tag is_exn_tag small_enough_int word_shift)
open bvlSem (MutBlock ValueArray ref)
open closLang (Str const_part)
open copying_gc (full_gc)
open dataSem (Boolv dest_thunk dest_thunk_ret do_build do_build_const do_cmp do_cmp_list do_part finalise_cons isClos list_to_v small_num smallnum_witness_length state v v_to_list vb_size vs_depth vs_depth_list)
open data_space (num_size part_space_req)
open data_to_word (Generational None Simple all_ones byte_len config const_parts_to_words encode_header gc_kind lookup_mem make_byte_header make_header make_ptr maxout_bits part_to_words parts_to_words ptr_bits shift_length small_int word64_tag write_bytes)
open gc_combined (gc_combined gen_state make_partial_conf)
open gc_shared (ADDR_APPLY ADDR_MAP Data DataElement Pointer Unused el_length gc_edge gc_related gc_state heap_address heap_element heap_expand heap_filter heap_length heap_lookup heap_ok heap_split isDataElement isForwardPointer isSomeDataElement reachable_addresses)
open gen_gc (gc_move gc_move_data gc_move_list gc_move_loop gc_move_refs gen_gc gen_gc_conf)
open gen_gc_partial (gen_gc_partial_conf partial_gc)
open int_bitwise (int_bit int_not int_or)
open misc (UPDATE_LIST good_dimindex word_list word_list_exists)
open mlstring (compare compare_aux implode mlstring)
open multiword (mw2n mw_cmp)
open semanticPrimitives (Cmp_val cmp_result compare_int copy_array index_in_bounds str_cmp xor_bytes)
open set_sep (SEP_EXISTS SEP_T STAR emp fun2set one)
open sptree (delete domain insert lookup union)
open stackLang (CurrHeap EndOfHeap NextFree TriggerGC store_name)
open wordSem (Loc MustTerminate_limit Word isWord mem_load_byte_aux mem_store_byte_aux theWord word_loc write_bytearray)
open word_gcFunctions (decode_length)

/- HOL4: ∀xs ys a dm m m1.
    store_list a (xs ++ ys) m dm = SOME m1 ⇔
    ∃m0. store_list a xs m dm = SOME m0 ∧ store_list (a + bytes_in_word * n2w (LENGTH xs)) ys m0 dm = SOME m1 -/
theorem store_list_append {α : Type} [Nonempty α] (xs : List (word_loc α)) (ys : List (word_loc α)) (a : word α) (dm : word α → Prop) (m : word α → word_loc α) (m1 : word α → word_loc α) :
    (store_list a (APPEND xs ys) m dm = some m1) =
      ∃ m0,
        store_list a xs m dm = some m0 ∧
          store_list (word_add a (word_mul bytes_in_word (n2w (LENGTH xs)))) ys m0 dm = some m1 := by replayed

/- HOL4: ∀a xs m dm m1. store_list a xs m dm = SOME m1 ⇒ ∀n. n < LENGTH xs ⇒ a + n2w n * bytes_in_word ∈ dm -/
theorem store_list_domain {α : Type} [Nonempty α] (a : word α) (xs : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (m1 : word α → word_loc α) :
    store_list a xs m dm = some m1 → ∀ (n : Nat), n < LENGTH xs → IN (word_add a (word_mul (n2w n) bytes_in_word)) dm := by
  hol4 ⟨a xs m dm m1⟩ (Induct_on xs
  \\ rw_ [store_list_def]
  \\ res_tac
  \\ Cases_on n
  \\ fs [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: ∀w1 a m dm m' w2.
    store_list a (w1 ++ w2) m dm = SOME m' ⇒
    ∃m''. store_list a w1 m dm = SOME m'' ∧ store_list (a + n2w (LENGTH w1) * bytes_in_word) w2 m'' dm = SOME m' -/
theorem store_list_append_imp {α : Type} [Nonempty α] (w1 : List (word_loc α)) (a : word α) (m : word α → word_loc α) (dm : word α → Prop) (m' : word α → word_loc α) (w2 : List (word_loc α)) :
    store_list a (APPEND w1 w2) m dm = some m' →
      ∃ m'',
        store_list a w1 m dm = some m'' ∧
          store_list (word_add a (word_mul (n2w (LENGTH w1)) bytes_in_word)) w2 m'' dm = some m' := by
  hol4 ⟨w1 a m dm m' w2⟩ (Induct
  \\ rw_ [store_list_def]
  \\ first_x_assum drule
  \\ rw_ []
  \\ rw_ []
  \\ rw_ [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: ∀ws a m dm m'.
    store_list a ws m dm = SOME m' ∧ (∀i. i < LENGTH ws ⇒ a + n2w i * bytes_in_word ≠ a') ⇒
    store_list a ws m⦇a' ↦ v⦈ dm = SOME m'⦇a' ↦ v⦈ -/
theorem store_list_update_m_outside {α : Type} [Nonempty α] (a' : word α) (v : word_loc α) (ws : List (word_loc α)) (a : word α) (m : word α → word_loc α) (dm : word α → Prop) (m' : word α → word_loc α) :
    (store_list a ws m dm = some m' ∧ ∀ (i : Nat), i < LENGTH ws → ¬word_add a (word_mul (n2w i) bytes_in_word) = a') →
      store_list a ws (UPDATE a' v m) dm = some (UPDATE a' v m') := by
  hol4 ⟨ws a m dm m'⟩ (Induct
  \\ rw_ [store_list_def]
  \\ first_x_assum drule
  \\ impl_tac
  >- (qx_gen_tac i
   \\ first_x_assum (qspecl_then [Nat.succ i] mp_tac)
   \\ simp_ [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])
  \\ disch_then (gsym subst_all)
  \\ AP_THM_TAC
  \\ AP_TERM_TAC
  \\ match_mp_tac UPDATE_COMMUTES
  \\ first_x_assum (qspecl_then [0] mp_tac)
  \\ simp_ [])

/- HOL4: copy_word_chunk (SUC k) a1 a2 m =
  (copy_word_chunk k a1 a2 m)⦇a2 + n2w k * bytes_in_word ↦ m (a1 + n2w k * bytes_in_word)⦈ -/
theorem copy_word_chunk_SUC {α β : Type} [Nonempty α] [Nonempty β] (k : Nat) (a1 : word α) (a2 : word α) (m : word α → β) :
    copy_word_chunk (Nat.succ k) a1 a2 m =
      UPDATE (word_add a2 (word_mul (n2w k) bytes_in_word)) (m (word_add a1 (word_mul (n2w k) bytes_in_word)))
        (copy_word_chunk k a1 a2 m) := by
  hol4 ⟨⟩ (simp_ [copy_word_chunk_def, GENLIST, FOLDL_SNOC])

/- HOL4: ∀count copy_source copy_target memory address.
    (∀i. i < count ⇒ copy_target + n2w i * bytes_in_word ≠ address) ⇒
    copy_word_chunk count copy_source copy_target memory address = memory address -/
theorem copy_word_chunk_unchanged {α β : Type} [Nonempty α] [Nonempty β] (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → β) (address : word α) :
    (∀ (i : Nat), i < count → ¬word_add copy_target (word_mul (n2w i) bytes_in_word) = address) →
      copy_word_chunk count copy_source copy_target memory address = memory address := by replayed

/- HOL4: ∀count copy_source copy_target memory domain.
    (∀i. i < count ⇒ copy_target + n2w i * bytes_in_word ∈ domain) ⇒
    store_list copy_target (GENLIST (λi. memory (copy_source + n2w i * bytes_in_word)) count) memory domain =
    SOME (copy_word_chunk count copy_source copy_target memory) -/
theorem copy_word_chunk_store_list {α : Type} [Nonempty α] (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → word_loc α) (domain : word α → Prop) :
    (∀ (i : Nat), i < count → IN (word_add copy_target (word_mul (n2w i) bytes_in_word)) domain) →
      store_list copy_target (GENLIST (fun i => memory (word_add copy_source (word_mul (n2w i) bytes_in_word))) count)
          memory domain =
        some (copy_word_chunk count copy_source copy_target memory) := by replayed

/- HOL4: copy_base + n2w copy_prefix * bytes_in_word + n2w copy_index * bytes_in_word =
  copy_base + n2w (copy_index + copy_prefix) * bytes_in_word -/
theorem copy_word_address_add {α : Type} [Nonempty α] (copy_base : word α) (copy_prefix : Nat) (copy_index : Nat) :
    word_add (word_add copy_base (word_mul (n2w copy_prefix) bytes_in_word)) (word_mul (n2w copy_index) bytes_in_word) =
      word_add copy_base (word_mul (n2w (copy_index + copy_prefix)) bytes_in_word) := by
  hol4 ⟨⟩ (simp_ [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: copy_base + bytes_in_word + n2w copy_index * bytes_in_word = copy_base + n2w (SUC copy_index) * bytes_in_word -/
theorem copy_word_address_SUC {α : Type} [Nonempty α] (copy_base : word α) (copy_index : Nat) :
    word_add (word_add copy_base bytes_in_word) (word_mul (n2w copy_index) bytes_in_word) =
      word_add copy_base (word_mul (n2w (Nat.succ copy_index)) bytes_in_word) := by
  hol4 ⟨⟩ (simp_ [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: ∀count copy_source copy_target memory domain.
    (∀i. i < count ⇒ copy_source + n2w i * bytes_in_word ∈ domain) ∧
    (∀i j. i < j ∧ j < count ⇒ copy_target + n2w i * bytes_in_word ≠ copy_source + n2w j * bytes_in_word) ⇒
    memcopy count copy_source copy_target memory domain =
    store_list copy_target (GENLIST (λi. memory (copy_source + n2w i * bytes_in_word)) count) memory domain -/
theorem memcopy_store_list {α : Type} [Nonempty α] (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → word_loc α) (domain : word α → Prop) :
    ((∀ (i : Nat), i < count → IN (word_add copy_source (word_mul (n2w i) bytes_in_word)) domain) ∧
        ∀ (i j : Nat),
          i < j ∧ j < count →
            ¬word_add copy_target (word_mul (n2w i) bytes_in_word) =
                word_add copy_source (word_mul (n2w j) bytes_in_word)) →
      memcopy count copy_source copy_target memory domain =
        store_list copy_target (GENLIST (fun i => memory (word_add copy_source (word_mul (n2w i) bytes_in_word))) count)
          memory domain := by replayed

/- HOL4: ∀count copy_source copy_target memory domain.
    (∀i. i < count ⇒ copy_source + n2w i * bytes_in_word ∈ domain ∧ copy_target + n2w i * bytes_in_word ∈ domain) ∧
    (∀i j. i < j ∧ j < count ⇒ copy_target + n2w j * bytes_in_word ≠ copy_source + n2w i * bytes_in_word) ∧
    (∀i j. i < count ∧ j < count ∧ copy_target + n2w i * bytes_in_word = copy_target + n2w j * bytes_in_word ⇒ i = j) ⇒
    memcopy_bwd count (copy_source + n2w count * bytes_in_word) (copy_target + n2w count * bytes_in_word) memory domain =
    store_list copy_target (GENLIST (λi. memory (copy_source + n2w i * bytes_in_word)) count) memory domain -/
theorem memcopy_bwd_store_list {α : Type} [Nonempty α] (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → word_loc α) (domain : word α → Prop) :
    ((∀ (i : Nat),
          i < count →
            IN (word_add copy_source (word_mul (n2w i) bytes_in_word)) domain ∧
              IN (word_add copy_target (word_mul (n2w i) bytes_in_word)) domain) ∧
        (∀ (i j : Nat),
            i < j ∧ j < count →
              ¬word_add copy_target (word_mul (n2w j) bytes_in_word) =
                  word_add copy_source (word_mul (n2w i) bytes_in_word)) ∧
          ∀ (i j : Nat),
            i < count ∧
                j < count ∧
                  word_add copy_target (word_mul (n2w i) bytes_in_word) =
                    word_add copy_target (word_mul (n2w j) bytes_in_word) →
              i = j) →
      memcopy_bwd count (word_add copy_source (word_mul (n2w count) bytes_in_word))
          (word_add copy_target (word_mul (n2w count) bytes_in_word)) memory domain =
        store_list copy_target (GENLIST (fun i => memory (word_add copy_source (word_mul (n2w i) bytes_in_word))) count)
          memory domain := by replayed

/- HOL4: ∀count copy_source copy_target memory domain.
    (∀i. i < count ⇒ copy_source + n2w i * bytes_in_word ∈ domain ∧ copy_target + n2w i * bytes_in_word ∈ domain) ∧
    (∀i j. i < count ∧ j < count ⇒ copy_target + n2w i * bytes_in_word ≠ copy_source + n2w j * bytes_in_word) ⇒
    memcopy6 count copy_source copy_target memory domain =
    store_list copy_target (GENLIST (λi. memory (copy_source + n2w i * bytes_in_word)) count) memory domain -/
theorem memcopy6_store_list {α : Type} [Nonempty α] (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → word_loc α) (domain : word α → Prop) :
    ((∀ (i : Nat),
          i < count →
            IN (word_add copy_source (word_mul (n2w i) bytes_in_word)) domain ∧
              IN (word_add copy_target (word_mul (n2w i) bytes_in_word)) domain) ∧
        ∀ (i j : Nat),
          i < count ∧ j < count →
            ¬word_add copy_target (word_mul (n2w i) bytes_in_word) =
                word_add copy_source (word_mul (n2w j) bytes_in_word)) →
      memcopy6 count copy_source copy_target memory domain =
        store_list copy_target (GENLIST (fun i => memory (word_add copy_source (word_mul (n2w i) bytes_in_word))) count)
          memory domain := by replayed

/- HOL4: copy_target + copy_write_offset = copy_source + copy_read_offset ⇒
  copy_target − copy_source = copy_read_offset − copy_write_offset -/
theorem copy_word_address_difference {α : Type} [Nonempty α] (copy_target : word α) (copy_write_offset : word α) (copy_source : word α) (copy_read_offset : word α) :
    word_add copy_target copy_write_offset = word_add copy_source copy_read_offset →
      word_sub copy_target copy_source = word_sub copy_read_offset copy_write_offset := by
  hol4 ⟨⟩ (disch_then (then_ap (fun (pointer : word α) => pointer - copy_write_offset - copy_source) mp_tac)
  \\ simp_ [WORD_ADD_SUB, WORD_ADD_SUB_ASSOC, WORD_ADD_SUB2, WORD_SUB_ADD2])

/- HOL4: copy_write_byte < copy_read_byte ∧ copy_read_byte < copy_span_bytes ∧ copy_span_bytes < dimword (:α) ∧
  copy_target + n2w copy_write_byte = copy_source + n2w copy_read_byte ⇒
  0 < w2n (copy_target − copy_source) ∧ copy_target − copy_source <₊ n2w copy_span_bytes -/
theorem copy_word_forward_alias {α : Type} [Nonempty α] (copy_write_byte : Nat) (copy_read_byte : Nat) (copy_span_bytes : Nat) (copy_target : word α) (copy_source : word α) :
    copy_write_byte < copy_read_byte ∧
        copy_read_byte < copy_span_bytes ∧
          copy_span_bytes < dimword α ∧
            word_add copy_target (n2w copy_write_byte) = word_add copy_source (n2w copy_read_byte) →
      0 < w2n (word_sub copy_target copy_source) ∧ word_lo (word_sub copy_target copy_source) (n2w copy_span_bytes) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (copy_write_byte ≤ copy_read_byte) by_ decide_tac
  \\ hol_have (copy_read_byte - copy_write_byte < dimword (α)) by_ decide_tac
  \\ drule copy_word_address_difference
  \\ strip_tac
  \\ simp_ [GSYM n2w_sub, WORD_LO, w2n_n2w, LESS_MOD]
  \\ decide_tac)

/- HOL4: 0 < w2n copy_difference ∧ copy_difference <₊ n2w copy_span_bytes ∧ 2 * copy_span_bytes < dimword (:α) ⇒
  ¬(-copy_difference <₊ n2w copy_span_bytes) -/
theorem copy_word_opposite_range {α : Type} [Nonempty α] (copy_difference : word α) (copy_span_bytes : Nat) :
    0 < w2n copy_difference ∧ word_lo copy_difference (n2w copy_span_bytes) ∧ 2 * copy_span_bytes < dimword α →
      ¬word_lo (word_2comp copy_difference) (n2w copy_span_bytes) := by replayed

/- HOL4: 0 < dimindex (:α) DIV 8 ∧ copy_count * (dimindex (:α) DIV 8) < dimword (:α) ∧ copy_write_index < copy_read_index ∧
  copy_read_index < copy_count ∧
  copy_target + n2w copy_write_index * bytes_in_word = copy_source + n2w copy_read_index * bytes_in_word ⇒
  0 < w2n (copy_target − copy_source) ∧ copy_target − copy_source <₊ n2w copy_count * bytes_in_word -/
theorem copy_word_forward_overlap {α : Type} [Nonempty α] (copy_count : Nat) (copy_write_index : Nat) (copy_read_index : Nat) (copy_target : word α) (copy_source : word α) :
    0 < dimindex α / 8 ∧
        copy_count * (dimindex α / 8) < dimword α ∧
          copy_write_index < copy_read_index ∧
            copy_read_index < copy_count ∧
              word_add copy_target (word_mul (n2w copy_write_index) bytes_in_word) =
                word_add copy_source (word_mul (n2w copy_read_index) bytes_in_word) →
      0 < w2n (word_sub copy_target copy_source) ∧
        word_lo (word_sub copy_target copy_source) (word_mul (n2w copy_count) bytes_in_word) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (copy_write_index * (dimindex (α) / 8) < copy_read_index * (dimindex (α) / 8)) by_ simp_ [LT_MULT_RCANCEL]
  \\ hol_have (copy_read_index * (dimindex (α) / 8) < copy_count * (dimindex (α) / 8)) by_ simp_ [LT_MULT_RCANCEL]
  \\ hol_have ((copy_target : word α) + n2w (copy_write_index * (dimindex (α) / 8)) = copy_source + n2w (copy_read_index * (dimindex (α) / 8))) by_ fs [bytes_in_word_def, word_mul_n2w]
  \\ drule_all copy_word_forward_alias
  \\ strip_tac
  \\ simp_ [bytes_in_word_def, word_mul_n2w])

/- HOL4: 0 < dimindex (:α) DIV 8 ∧ copy_count * (dimindex (:α) DIV 8) < dimword (:α) ∧
  ¬(copy_target − copy_source <₊ n2w copy_count * bytes_in_word) ∧ copy_write_index < copy_read_index ∧
  copy_read_index < copy_count ⇒
  copy_target + n2w copy_write_index * bytes_in_word ≠ copy_source + n2w copy_read_index * bytes_in_word -/
theorem copy_word_forward_safe {α : Type} [Nonempty α] (copy_count : Nat) (copy_target : word α) (copy_source : word α) (copy_write_index : Nat) (copy_read_index : Nat) :
    0 < dimindex α / 8 ∧
        copy_count * (dimindex α / 8) < dimword α ∧
          ¬word_lo (word_sub copy_target copy_source) (word_mul (n2w copy_count) bytes_in_word) ∧
            copy_write_index < copy_read_index ∧ copy_read_index < copy_count →
      ¬word_add copy_target (word_mul (n2w copy_write_index) bytes_in_word) =
          word_add copy_source (word_mul (n2w copy_read_index) bytes_in_word) := by replayed

/- HOL4: 0 < dimindex (:α) DIV 8 ∧ 2 * (copy_count * (dimindex (:α) DIV 8)) < dimword (:α) ∧
  copy_target − copy_source <₊ n2w copy_count * bytes_in_word ∧ copy_read_index < copy_write_index ∧
  copy_write_index < copy_count ⇒
  copy_target + n2w copy_write_index * bytes_in_word ≠ copy_source + n2w copy_read_index * bytes_in_word -/
theorem copy_word_backward_safe {α : Type} [Nonempty α] (copy_count : Nat) (copy_target : word α) (copy_source : word α) (copy_read_index : Nat) (copy_write_index : Nat) :
    0 < dimindex α / 8 ∧
        2 * (copy_count * (dimindex α / 8)) < dimword α ∧
          word_lo (word_sub copy_target copy_source) (word_mul (n2w copy_count) bytes_in_word) ∧
            copy_read_index < copy_write_index ∧ copy_write_index < copy_count →
      ¬word_add copy_target (word_mul (n2w copy_write_index) bytes_in_word) =
          word_add copy_source (word_mul (n2w copy_read_index) bytes_in_word) := by replayed

/- HOL4: 0 < dimindex (:α) DIV 8 ∧ copy_count * (dimindex (:α) DIV 8) < dimword (:α) ∧ copy_first_index < copy_count ∧
  copy_second_index < copy_count ∧
  copy_target + n2w copy_first_index * bytes_in_word = copy_target + n2w copy_second_index * bytes_in_word ⇒
  copy_first_index = copy_second_index -/
theorem copy_word_addresses_distinct {α : Type} [Nonempty α] (copy_count : Nat) (copy_first_index : Nat) (copy_second_index : Nat) (copy_target : word α) :
    0 < dimindex α / 8 ∧
        copy_count * (dimindex α / 8) < dimword α ∧
          copy_first_index < copy_count ∧
            copy_second_index < copy_count ∧
              word_add copy_target (word_mul (n2w copy_first_index) bytes_in_word) =
                word_add copy_target (word_mul (n2w copy_second_index) bytes_in_word) →
      copy_first_index = copy_second_index := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (copy_first_index * (dimindex (α) / 8) < copy_count * (dimindex (α) / 8) ∧ copy_second_index * (dimindex (α) / 8) < copy_count * (dimindex (α) / 8)) by_ simp_ [LT_MULT_RCANCEL]
  \\ hol_have (copy_first_index * (dimindex (α) / 8) < dimword (α) ∧ copy_second_index * (dimindex (α) / 8) < dimword (α)) by_ decide_tac
  \\ fs [WORD_EQ_ADD_LCANCEL, bytes_in_word_def, word_mul_n2w, n2w_11, LESS_MOD, EQ_MULT_RCANCEL]
  \\ decide_tac)

/- HOL4: 0 < dimindex (:α) DIV 8 ∧ copy_count * (dimindex (:α) DIV 8) < dimword (:α) ∧
  ¬(copy_target − copy_source <₊ n2w copy_count * bytes_in_word) ∧
  ¬(copy_source − copy_target <₊ n2w copy_count * bytes_in_word) ∧ copy_write_index < copy_count ∧
  copy_read_index < copy_count ⇒
  copy_target + n2w copy_write_index * bytes_in_word ≠ copy_source + n2w copy_read_index * bytes_in_word -/
theorem copy_word_ranges_disjoint {α : Type} [Nonempty α] (copy_count : Nat) (copy_target : word α) (copy_source : word α) (copy_write_index : Nat) (copy_read_index : Nat) :
    0 < dimindex α / 8 ∧
        copy_count * (dimindex α / 8) < dimword α ∧
          ¬word_lo (word_sub copy_target copy_source) (word_mul (n2w copy_count) bytes_in_word) ∧
            ¬word_lo (word_sub copy_source copy_target) (word_mul (n2w copy_count) bytes_in_word) ∧
              copy_write_index < copy_count ∧ copy_read_index < copy_count →
      ¬word_add copy_target (word_mul (n2w copy_write_index) bytes_in_word) =
          word_add copy_source (word_mul (n2w copy_read_index) bytes_in_word) := by replayed

/- HOL4: ∀xs ys a. eq_explode a m dm (xs ++ ys) = eq_explode a m dm xs ++ eq_explode (a + n2w (LENGTH xs) * bytes_in_word) m dm ys -/
theorem eq_explode_APPEND {δ γ β α : Type} [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (m : word β → γ) (dm : δ) (xs : List α) (ys : List α) (a : word β) :
    eq_explode a m dm (APPEND xs ys) =
      APPEND (eq_explode a m dm xs) (eq_explode (word_add a (word_mul (n2w (LENGTH xs)) bytes_in_word)) m dm ys) := by
  hol4 ⟨xs ys a⟩ (Induct
  \\ fs [eq_explode_def, bytes_in_word_def, word_mul_n2w]
  \\ fs [RIGHT_ADD_DISTRIB]
  \\ fs [GSYM word_add_n2w])

/- HOL4: ∀xs ys a. eq_assum a m dm (xs ++ ys) ⇔ eq_assum a m dm xs ∧ eq_assum (a + n2w (LENGTH xs) * bytes_in_word) m dm ys -/
theorem eq_assum_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (m : γ) (dm : word β → Prop) (xs : List α) (ys : List α) (a : word β) :
    eq_assum a m dm (APPEND xs ys) =
      (eq_assum a m dm xs ∧ eq_assum (word_add a (word_mul (n2w (LENGTH xs)) bytes_in_word)) m dm ys) := by
  hol4 ⟨xs ys a⟩ (Induct
  \\ fs [eq_assum_def, bytes_in_word_def, word_mul_n2w]
  \\ fs [RIGHT_ADD_DISTRIB]
  \\ fs [GSYM word_add_n2w]
  \\ rw_ []
  \\ eq_tac
  \\ rw_ [])

/- HOL4: ∀copy_values copy_base.
    eq_explode copy_base copy_memory copy_domain copy_values =
    ZIP (copy_values,GENLIST (λi. copy_memory (copy_base + n2w i * bytes_in_word)) (LENGTH copy_values)) -/
theorem eq_explode_GENLIST {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (copy_memory : word α → γ) (copy_domain : δ) (copy_values : List β) (copy_base : word α) :
    eq_explode copy_base copy_memory copy_domain copy_values =
      ZIP
        (copy_values,
          GENLIST (fun i => copy_memory (word_add copy_base (word_mul (n2w i) bytes_in_word))) (LENGTH copy_values)) := by
  hol4 ⟨copy_values copy_base⟩ (Induct
  >~ [(LENGTH [])]
  >- simp_ [eq_explode_def, GENLIST, ZIP]
  \\ qx_gen_tac copy_base
  \\ simp_ [eq_explode_def, LENGTH, GENLIST_CONS, ZIP, WORD_MULT_CLAUSES, WORD_ADD_0, o_DEF, copy_word_address_SUC])

/- HOL4: ∀copy_values copy_base.
    eq_assum copy_base copy_memory copy_domain copy_values ⇔
    ∀i. i < LENGTH copy_values ⇒ copy_base + n2w i * bytes_in_word ∈ copy_domain -/
theorem eq_assum_GENLIST {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (copy_memory : γ) (copy_domain : word α → Prop) (copy_values : List β) (copy_base : word α) :
    eq_assum copy_base copy_memory copy_domain copy_values =
      ∀ (i : Nat), i < LENGTH copy_values → IN (word_add copy_base (word_mul (n2w i) bytes_in_word)) copy_domain := by
  hol4 ⟨copy_values copy_base⟩ (Induct
  >~ [(LENGTH [])]
  >- simp_ [eq_assum_def]
  \\ rpt gen_tac
  \\ once_rewrite_tac [FORALL_NUM]
  \\ simp_ [eq_assum_def, LENGTH, WORD_MULT_CLAUSES, WORD_ADD_0, LESS_MONO_EQ, SUC_POS, copy_word_address_SUC])
hol4_add_simps «data_to_word».«arch_size»
hol4_del_simps «NORMEQ_CONV» «lift_disj_eq» «lift_imp_disj»
hol4_add_simps «LENGTH_REPLICATE»

/- HOL4: mem_load_byte_aux m⦇b ↦ Word v⦈ dm be a =
  if byte_align a = b then if b ∈ dm then SOME (get_byte a v be) else NONE else mem_load_byte_aux m dm be a -/
theorem mem_load_byte_aux_update_word {α : Type} [Nonempty α] (b : word α) (v : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (a : word α) :
    mem_load_byte_aux (UPDATE b (Word v) m) dm be a =
      if byte_align a = b then if IN b dm then some (get_byte a v be) else none else mem_load_byte_aux m dm be a := by
  hol4 ⟨⟩ (Cases_on (byte_align a = b)
  \\ rw_ [mem_load_byte_aux_def, APPLY_UPDATE_THM])

/- HOL4: good_dimindex (:α) ∧ d < dimindex (:α) DIV 8 ∧ i < dimindex (:α) DIV 8 ⇒
  get_byte (n2w i)
    (if be then hi ≪ (8 * (dimindex (:α) DIV 8 − d)) ‖ lo ⋙ (8 * d)
     else (hi ⋙ (8 * (dimindex (:α) DIV 8 − d)) ‖ lo ≪ (8 * d))) be =
  if i < d then get_byte (n2w (dimindex (:α) DIV 8 − d + i)) hi be else get_byte (n2w (i − d)) lo be -/
theorem get_byte_shift_merge {α : Type} [Nonempty α] (d : Nat) (i : Nat) (be : Prop) (hi : word α) (lo : word α) :
    good_dimindex α ∧ d < dimindex α / 8 ∧ i < dimindex α / 8 →
      get_byte (n2w i)
          (if be then word_or (word_lsl hi (8 * (dimindex α / 8 - d))) (word_lsr lo (8 * d))
          else word_or (word_lsr hi (8 * (dimindex α / 8 - d))) (word_lsl lo (8 * d)))
          be =
        if i < d then get_byte (n2w (dimindex α / 8 - d + i)) hi be else get_byte (n2w (i - d)) lo be := by replayed

/- HOL4: good_dimindex (:α) ∧ d < dimindex (:α) DIV 8 ∧ i < dimindex (:α) DIV 8 ⇒
  get_byte (n2w i)
    (if be then old && -1w ≪ (8 * (dimindex (:α) DIV 8 − d)) ‖ lo ⋙ (8 * d)
     else (old && -1w ⋙ (8 * (dimindex (:α) DIV 8 − d)) ‖ lo ≪ (8 * d))) be =
  if i < d then get_byte (n2w i) old be else get_byte (n2w (i − d)) lo be -/
theorem get_byte_shift_first {α : Type} [Nonempty α] (d : Nat) (i : Nat) (be : Prop) (old : word α) (lo : word α) :
    good_dimindex α ∧ d < dimindex α / 8 ∧ i < dimindex α / 8 →
      get_byte (n2w i)
          (if be then
            word_or (word_and old (word_lsl (word_2comp (n2w 1)) (8 * (dimindex α / 8 - d)))) (word_lsr lo (8 * d))
          else word_or (word_and old (word_lsr (word_2comp (n2w 1)) (8 * (dimindex α / 8 - d)))) (word_lsl lo (8 * d)))
          be =
        if i < d then get_byte (n2w i) old be else get_byte (n2w (i - d)) lo be := by replayed

/- HOL4: good_dimindex (:α) ∧ d < dimindex (:α) DIV 8 ∧ i < dimindex (:α) DIV 8 ⇒
  get_byte (n2w i)
    (if be then hi ≪ (8 * (dimindex (:α) DIV 8 − d)) ‖ old && -1w ⋙ (8 * d)
     else (hi ⋙ (8 * (dimindex (:α) DIV 8 − d)) ‖ old && -1w ≪ (8 * d))) be =
  if i < d then get_byte (n2w (dimindex (:α) DIV 8 − d + i)) hi be else get_byte (n2w i) old be -/
theorem get_byte_shift_last {α : Type} [Nonempty α] (d : Nat) (i : Nat) (be : Prop) (hi : word α) (old : word α) :
    good_dimindex α ∧ d < dimindex α / 8 ∧ i < dimindex α / 8 →
      get_byte (n2w i)
          (if be then
            word_or (word_lsl hi (8 * (dimindex α / 8 - d))) (word_and old (word_lsr (word_2comp (n2w 1)) (8 * d)))
          else word_or (word_lsr hi (8 * (dimindex α / 8 - d))) (word_and old (word_lsl (word_2comp (n2w 1)) (8 * d))))
          be =
        if i < d then get_byte (n2w (dimindex α / 8 - d + i)) hi be else get_byte (n2w i) old be := by replayed

/- HOL4: ∀w v. w = v ⇔ ∀n. word_bit n w ⇔ word_bit n v -/
theorem word_eq_word_bit {α : Type} [Nonempty α] (w : word α) (v : word α) :
    (w = v) = ∀ (n : Nat), word_bit n w = word_bit n v := by replayed

/- HOL4: ∀n. ZIP (REPLICATE n x,REPLICATE n y) = REPLICATE n (x,y) -/
theorem ZIP_REPLICATE {α β : Type} [Nonempty α] [Nonempty β] (x : α) (y : β) (n : Nat) :
    ZIP (REPLICATE n x, REPLICATE n y) = REPLICATE n (x, y) := by
  hol4 ⟨n⟩ (Induct
  \\ fs [REPLICATE])

/- HOL4: ∀n l c r. n < LENGTH l + (LENGTH r + 1) ⇒ MEM (l ++ [c] ++ r)❲n❳ l ∨ (l ++ [c] ++ r)❲n❳ = c ∨ MEM (l ++ [c] ++ r)❲n❳ r -/
theorem MEM_EL_APPEND_MID {α : Type} [Nonempty α] (n : Nat) (l : List α) (c : α) (r : List α) :
    n < LENGTH l + (LENGTH r + 1) →
      MEM (EL n (APPEND (APPEND l [c]) r)) l ∨
        EL n (APPEND (APPEND l [c]) r) = c ∨ MEM (EL n (APPEND (APPEND l [c]) r)) r := by
  hol4 ⟨n l c r⟩ (rw_ []
  \\ hol_have (MEM (EL n (l ++ [c] ++ r)) (l ++ [c] ++ r)) by_ (irule EL_MEM
   \\ gvs [])
  \\ gvs [])

/- HOL4: SUM ls ≤ MAX_LIST ls * LENGTH ls -/
theorem MAX_LIST_sum_bound (ls : List Nat) : SUM ls ≤ MAX_LIST ls * LENGTH ls := by replayed

/- HOL4: ∀l1 l2. LIST_REL $<= l1 l2 ⇒ MAX_LIST l1 ≤ MAX_LIST l2 -/
theorem MAX_LIST_bounded_elements (l1 : List Nat) (l2 : List Nat) :
    LIST_REL LE.le l1 l2 → MAX_LIST l1 ≤ MAX_LIST l2 := by replayed

/- HOL4: ∀f l. (∀x y. x < y ⇒ f x < f y) ⇒ MAX_LIST (MAP f l) = if NULL l then 0 else f (MAX_LIST l) -/
theorem MAX_LIST_MAP (f : Nat → Nat) (l : List Nat) :
    (∀ (x y : Nat), x < y → f x < f y) → MAX_LIST (MAP f l) = if NULL l then 0 else f (MAX_LIST l) := by replayed

/- HOL4: w2i (i2w i) = i ⇒ INT_MIN (:α) ≤ i ∧ i ≤ INT_MAX (:α) -/
theorem w2i_i2w_IMP {α : Type} [Nonempty α] (i : Int) :
    w2i (i2w i : word α) = i → integer_word.INT_MIN α ≤ i ∧ i ≤ integer_word.INT_MAX α := by replayed

/- HOL4: ∀a b. i2w a − i2w b = i2w (a − b) -/
theorem word_i2w_sub {α : Type} [Nonempty α] (a : Int) (b : Int) :
    (word_sub (i2w a) (i2w b) : word α) = i2w (a - b) := by
  hol4 ⟨a b⟩ (fs [integer_word.word_i2w_add, word_sub_def, integer.int_sub, integer_word.MULT_MINUS_ONE])

/- HOL4: ∀n radix chunk.
    0 < radix ∧ 0 < chunk ⇒
    n DIV radix = n DIV (radix * chunk) * chunk + 2 * n MOD (2 * (radix * chunk)) DIV (2 * radix) -/
theorem smallnum_div_prefix (n : Nat) (radix : Nat) (chunk : Nat) :
    0 < radix ∧ 0 < chunk → n / radix = n / (radix * chunk) * chunk + 2 * n % (2 * (radix * chunk)) / (2 * radix) := by
  hol4 ⟨n radix chunk⟩ (rpt strip_tac
  \\ simp_ [GSYM MOD_COMMON_FACTOR, ZERO_LESS_MULT, MULT_DIV_MULT]
  \\ with_thm DIVISION (qspecl_then [chunk] mp_tac)
  \\ simp_ []
  \\ disch_then (qspecl_then [n / radix] mp_tac)
  \\ simp_ [DIV_DIV_DIV_MULT, DIV_MOD_MOD_DIV])

/- HOL4: ∀x d. 0 < d ∧ x < 2 * d ⇒ x DIV d = (if x < d then 0 else 1) ∧ x MOD d = if x < d then x else x − d -/
theorem smallnum_div_digit (x : Nat) (d : Nat) :
    0 < d ∧ x < 2 * d → (x / d = if x < d then 0 else 1) ∧ x % d = if x < d then x else x - d := by
  hol4 ⟨x d⟩ (rpt strip_tac
  \\ Cases_on (x < d)
  \\ simp_ [LESS_DIV_EQ_ZERO, LESS_MOD]
  >- (simp_ [DIV_EQ_X]
   \\ decide_tac)
  \\ irule MOD_UNIQUE
  \\ qexists_tac (1)
  \\ decide_tac)

/- HOL4: ∀n d r radix chunk.
    0 < radix ∧ 0 < chunk ∧ 0 < d ∧ r < d ∧ n < 2 * (radix * chunk) ∧
    r * (2 * chunk) + n DIV radix < 2 * (radix * chunk) ⇒
    (let
       trial = 2 * r + n DIV (radix * chunk);
       shifted = 2 * n MOD (2 * (radix * chunk));
       total = r * (2 * chunk) + n DIV radix;
       pending = trial MOD d * chunk + shifted DIV (2 * radix)
     in
       trial < 2 * d ∧ trial < 2 * (radix * chunk) ∧ trial MOD d < d ∧ pending < 2 * (radix * chunk) ∧
       total DIV d = trial DIV d * chunk + pending DIV d ∧ total MOD d = pending MOD d) -/
theorem smallnum_div_step (n : Nat) (d : Nat) (r : Nat) (radix : Nat) (chunk : Nat) :
    0 < radix ∧ 0 < chunk ∧ 0 < d ∧ r < d ∧ n < 2 * (radix * chunk) ∧ r * (2 * chunk) + n / radix < 2 * (radix * chunk) →
      let trial := 2 * r + n / (radix * chunk);
      let shifted := 2 * n % (2 * (radix * chunk));
      let total := r * (2 * chunk) + n / radix;
      let pending := trial % d * chunk + shifted / (2 * radix);
      trial < 2 * d ∧
        trial < 2 * (radix * chunk) ∧
          trial % d < d ∧
            pending < 2 * (radix * chunk) ∧ total / d = trial / d * chunk + pending / d ∧ total % d = pending % d := by replayed

/- HOL4: ∀a w. ∃ws. Word64Rep a w = DataElement [] (LENGTH ws) (Word64Tag,ws) -/
theorem Word64Rep_DataElement {α : Type} [Nonempty α] (a : itself α) (w : word (Fin 64)) :
    ∃ ws,
      (Word64Rep α w : heap_element (word_loc α) (tag × List (word_loc α))) =
        heap_element.DataElement [] (LENGTH ws) (tag.Word64Tag, ws) := by
  hol4 ⟨a w⟩ (Cases
  \\ rw_ [Word64Rep_def])

/- HOL4: ThunkBlock ev1 x1 = ThunkBlock ev2 x2 ⇔ ev1 = ev2 ∧ x1 = x2 -/
theorem ThunkBlock_11 {α β : Type} [Nonempty α] [Nonempty β] (ev1 : thunk_mode) (x1 : heap_address α) (ev2 : thunk_mode) (x2 : heap_address α) :
    ((ThunkBlock ev1 x1 : heap_element α (tag × List β)) = ThunkBlock ev2 x2) = (ev1 = ev2 ∧ x1 = x2) := by
  hol4 ⟨⟩ (rewrite_tac [ThunkBlock_def]
  \\ simp_ [CONJ_ASSOC])
attribute [hol_ss] ThunkBlock_11

/- HOL4: ∀ck conf v refs x f tf heap.
    v_inv_ck ck conf v refs (x,f,tf,heap) ⇒ ∀ck'. ck' ≤ ck ⇒ v_inv_ck ck' conf v refs (x,f,tf,heap) -/
theorem v_inv_ck_mono {α : Type} [Nonempty α] (ck : Nat) (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv_ck ck conf v refs (x, f, tf, heap) → ∀ (ck' : Nat), ck' ≤ ck → v_inv_ck ck' conf v refs (x, f, tf, heap) := by replayed

/- HOL4: (v_inv conf (Number i) refs (x,f,tf,heap) ⇔
   if small_int (dimindex (:α)) i then x = Data (Word (Smallnum i))
   else ∃ptr. x = Pointer ptr (Word 0w) ∧ heap_lookup ptr heap = SOME (Bignum i)) ∧
  (v_inv conf (Word64 w) refs (x,f,tf,heap) ⇔
   ∃ptr. x = Pointer ptr (Word 0w) ∧ heap_lookup ptr heap = SOME (Word64Rep (:α) w)) ∧
  (v_inv conf (CodePtr n) refs (x,f,tf,heap) ⇔ x = Data (Loc n 0)) ∧
  (v_inv conf (RefPtr b n) refs (x,f,tf,heap) ⇔
   n ∈ FDOM f ∧ (∀ev v. lookup n refs ≠ SOME (Thunk ev v)) ∧
   (∀tg fin l c r. lookup n refs = SOME (MutBlock tg fin l c r) ⇒ ¬b) ∧
   x = Pointer f⟨n⟩ (ref_ptr_annot conf (lookup n refs)) ∨
   (∃ev v y.
      lookup n refs = SOME (Thunk ev v) ∧ (ev = Evaluated ⇒ dest_thunk v refs = NotThunk) ∧ n ∈ FDOM f ∧
      heap_lookup f⟨n⟩ heap = SOME (ThunkBlock ev y) ∧ v_inv conf v refs (y,f,tf,heap) ∧ ¬b ∧ x = Pointer f⟨n⟩ (Word 0w)) ∨
   ∃v. lookup n refs = SOME (Thunk Evaluated v) ∧ dest_thunk v refs = NotThunk ∧ ¬b ∧ v_inv conf v refs (x,f,tf,heap)) ∧
  (v_inv conf (Block ts n vs) refs (x,f,tf,heap) ⇔
   if vs = [] then
     if is_exn_tag n then
       ∃ptr. x = Pointer ptr (Word (ptr_bits conf n 0)) ∧ heap_lookup ptr heap = SOME (BlockRep n []) ∧ ts = 0
     else x = Data (Word (BlockNil n)) ∧ n < dimword (:α) DIV 4 ∧ ts = 0
   else
     ∃ptr xs.
       LIST_REL (λv x. v_inv conf v refs (x,f,tf,heap)) vs xs ∧ FLOOKUP tf ts = SOME ptr ∧
       x = Pointer ptr (Word (ptr_bits conf n (LENGTH xs))) ∧ heap_lookup ptr heap = SOME (BlockRep n xs)) -/
theorem v_inv_def {α : Type} [Nonempty α] (conf : config) (i : Int) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (w : word (Fin 64)) (n : Nat) (b : Prop) (ts : Nat) (vs : List v) :
    (v_inv conf (v.Number i) refs (x, f, tf, heap) =
        if small_int (dimindex α) i then x = heap_address.Data (Word (Smallnum i))
        else ∃ ptr, x = heap_address.Pointer ptr (Word (n2w 0)) ∧ heap_lookup ptr heap = some (Bignum i)) ∧
      (v_inv conf (v.Word64 w) refs (x, f, tf, heap) =
          ∃ ptr, x = heap_address.Pointer ptr (Word (n2w 0)) ∧ heap_lookup ptr heap = some (Word64Rep α w)) ∧
        v_inv conf (v.CodePtr n) refs (x, f, tf, heap) = (x = heap_address.Data (Loc n 0)) ∧
          v_inv conf (v.RefPtr b n) refs (x, f, tf, heap) =
              (IN n (FDOM f) ∧
                  (∀ (ev : thunk_mode) (v : v), ¬lookup n refs = some (bvlSem.Thunk ev v)) ∧
                    (∀ (tg : Nat) (fin : Prop) (l : List v) (c : v) (r : List v),
                        lookup n refs = some (MutBlock tg fin l c r) → ¬b) ∧
                      x = heap_address.Pointer (FAPPLY f n) (ref_ptr_annot conf (lookup n refs)) ∨
                (∃ ev v y,
                    lookup n refs = some (bvlSem.Thunk ev v) ∧
                      (ev = Evaluated → dest_thunk v refs = dest_thunk_ret.NotThunk) ∧
                        IN n (FDOM f) ∧
                          heap_lookup (FAPPLY f n) heap = some (ThunkBlock ev y) ∧
                            v_inv conf v refs (y, f, tf, heap) ∧
                              ¬b ∧ x = heap_address.Pointer (FAPPLY f n) (Word (n2w 0))) ∨
                  ∃ v,
                    lookup n refs = some (bvlSem.Thunk Evaluated v) ∧
                      dest_thunk v refs = dest_thunk_ret.NotThunk ∧ ¬b ∧ v_inv conf v refs (x, f, tf, heap)) ∧
            v_inv conf (v.Block ts n vs) refs (x, f, tf, heap) =
              if vs = [] then
                if is_exn_tag n then
                  ∃ ptr,
                    x = heap_address.Pointer ptr (Word (ptr_bits conf n 0)) ∧
                      heap_lookup ptr heap = some (BlockRep n []) ∧ ts = 0
                else x = heap_address.Data (Word (BlockNil n)) ∧ n < dimword α / 4 ∧ ts = 0
              else
                ∃ ptr xs,
                  LIST_REL (fun v x => v_inv conf v refs (x, f, tf, heap)) vs xs ∧
                    FLOOKUP tf ts = some ptr ∧
                      x = heap_address.Pointer ptr (Word (ptr_bits conf n (LENGTH xs))) ∧
                        heap_lookup ptr heap = some (BlockRep n xs) := by replayed

/- HOL4: v_inv conf (RefPtr T n) refs (x,f,tf,heap) ⇔
  n ∈ FDOM f ∧ (∀ev v. lookup n refs ≠ SOME (Thunk ev v)) ∧
  (∀tg fin l c r. lookup n refs ≠ SOME (MutBlock tg fin l c r)) ∧ x = Pointer f⟨n⟩ (Word 0w) -/
theorem v_inv_RefPtr_T {α : Type} [Nonempty α] (conf : config) (n : Nat) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf (v.RefPtr True n) refs (x, f, tf, heap) =
      (IN n (FDOM f) ∧
        (∀ (ev : thunk_mode) (v : v), ¬lookup n refs = some (bvlSem.Thunk ev v)) ∧
          (∀ (tg : Nat) (fin : Prop) (l : List v) (c : v) (r : List v), ¬lookup n refs = some (MutBlock tg fin l c r)) ∧
            x = heap_address.Pointer (FAPPLY f n) (Word (n2w 0))) := by replayed

/- HOL4: EVERY isWord ws ∧ ALL_DISTINCT ws ⇒ LENGTH ws ≤ dimword (:α) -/
theorem word_list_limit {α : Type} [Nonempty α] (ws : List (word_loc α)) :
    EVERY isWord ws ∧ ALL_DISTINCT ws → LENGTH ws ≤ dimword α := by replayed

/- HOL4: ∀n b. 0 < b ⇒ n MOD b = 0 ⇒ n < b ⇒ n = 0 -/
theorem MOD_EQ_0_0 (n : Nat) (b : Nat) : 0 < b → n % b = 0 → n < b → n = 0 := by replayed

/- HOL4: ∀xs ys. LIST_REL P xs ys ⇒ EVERY (λ(x,y). P y x) (ZIP (ys,xs)) -/
theorem EVERY2_IMP_EVERY {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop) (xs : List α) (ys : List β) :
    LIST_REL P xs ys → EVERY (fun (x, y) => P y x) (ZIP (ys, xs)) := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs [])

/- HOL4: ∀xs ys P1 P2. (∀x y. MEM x xs ∧ MEM y ys ∧ P1 x y ⇒ P2 x y) ⇒ LIST_REL P1 xs ys ⇒ LIST_REL P2 xs ys -/
theorem EVERY2_IMP_EVERY2 {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (ys : List β) (P1 : α → β → Prop) (P2 : α → β → Prop) :
    (∀ (x : α) (y : β), MEM x xs ∧ MEM y ys ∧ P1 x y → P2 x y) →
      LIST_REL P1 xs ys → LIST_REL P2 xs ys := by
  hol4 ⟨xs ys P1 P2⟩ (Induct
  \\ Cases_on ys
  \\ fs []
  \\ rpt strip_tac
  \\ metis_tac [])

/- HOL4: ∀l x zs P. MEM x l ∧ LIST_REL P zs l ⇒ ∃z. MEM z zs ∧ P z x -/
theorem MEM_EVERY2_IMP {α β : Type} [Nonempty α] [Nonempty β] (l : List α) (x : α) (zs : List β) (P : β → α → Prop) :
    MEM x l ∧ LIST_REL P zs l → ∃ z, MEM z zs ∧ P z x := by
  hol4 ⟨l x zs P⟩ (Induct
  \\ Cases_on zs
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀xs y ys zs P.
    LIST_REL P (xs ++ y::ys) zs ⇒
    ∃t1 t t2. zs = t1 ++ t::t2 ∧ LENGTH t1 = LENGTH xs ∧ LIST_REL P xs t1 ∧ P y t ∧ LIST_REL P ys t2 -/
theorem EVERY2_APPEND_CONS {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (y : α) (ys : List α) (zs : List β) (P : α → β → Prop) :
    LIST_REL P (APPEND xs (y :: ys)) zs →
      ∃ t1 t t2, zs = APPEND t1 (t :: t2) ∧ LENGTH t1 = LENGTH xs ∧ LIST_REL P xs t1 ∧ P y t ∧ LIST_REL P ys t2 := by replayed

/- HOL4: ∀xs ys. LIST_REL P xs ys ⇒ LIST_REL (λy x. P x y) ys xs -/
theorem EVERY2_SWAP {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop) (xs : List α) (ys : List β) :
    LIST_REL P xs ys → LIST_REL (fun y x => P x y) ys xs := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs [])

/- HOL4: ∀xs1 xs2 ys P. LIST_REL P (xs1 ++ xs2) ys ⇒ ∃ys1 ys2. ys = ys1 ++ ys2 ∧ LIST_REL P xs1 ys1 ∧ LIST_REL P xs2 ys2 -/
theorem EVERY2_APPEND_IMP_APPEND {α β : Type} [Nonempty α] [Nonempty β] (xs1 : List α) (xs2 : List α) (ys : List β) (P : α → β → Prop) :
    LIST_REL P (APPEND xs1 xs2) ys → ∃ ys1 ys2, ys = APPEND ys1 ys2 ∧ LIST_REL P xs1 ys1 ∧ LIST_REL P xs2 ys2 := by replayed

/- HOL4: ∀xs. LIST_REL P (MAP FST xs) (MAP SND xs) ⇔ EVERY (λ(x,y). P x y) xs -/
theorem EVERY2_MAP_FST_SND {β α : Type} [Nonempty β] [Nonempty α] (P : α → β → Prop) (xs : List (α × β)) :
    LIST_REL P (MAP Prod.fst xs) (MAP Prod.snd xs) = EVERY (fun (x, y) => P x y) xs := by
  hol4 ⟨xs⟩ (Induct
  \\ rw_ [LIST_REL_def]
  \\ Cases_on h
  \\ rw_ [])

/- HOL4: FAPPLY (f |+ p) = (FAPPLY f)⦇FST p ↦ SND p⦈ -/
theorem fapply_fupdate_update {α β : Type} [Nonempty α] [Nonempty β] (f : fmap α β) (p : α × β) :
    FAPPLY (FUPDATE f p) = UPDATE (Prod.fst p) (Prod.snd p) (FAPPLY f) := by
  hol4 ⟨⟩ (Cases_on p
  \\ simp_ [FUN_EQ_THM, FAPPLY_FUPDATE_THM, APPLY_UPDATE_THM]
  \\ rw_ [])

/- HOL4: ∀h1 z h2. heap_length h1 ≤ z ⇒ heap_lookup z (h1 ++ h2) = heap_lookup (z − heap_length h1) h2 -/
theorem heap_lookup_APPEND1 {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (z : Nat) (h2 : List (heap_element α β)) :
    heap_length h1 ≤ z → heap_lookup z (APPEND h1 h2) = heap_lookup (z - heap_length h1) h2 := by
  hol4 ⟨h1 z h2⟩ (Induct
  \\ fs [heap_lookup_def, heap_length_def]
  \\ rw_ []
  \\ simp_ []
  \\ fs []
  \\ Cases_on h
  \\ fs [el_length_def])

/- HOL4: ∀h1 z h2. z < heap_length h1 ⇒ heap_lookup z (h1 ++ h2) = heap_lookup z h1 -/
theorem heap_lookup_APPEND2 {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (z : Nat) (h2 : List (heap_element α β)) :
    z < heap_length h1 → heap_lookup z (APPEND h1 h2) = heap_lookup z h1 := by
  hol4 ⟨h1 z h2⟩ (Induct
  \\ fs [heap_lookup_def, heap_length_def]
  \\ rw_ []
  \\ simp_ [])

/- HOL4: heap_lookup a (h1 ++ h2) = if a < heap_length h1 then heap_lookup a h1 else heap_lookup (a − heap_length h1) h2 -/
theorem heap_lookup_APPEND {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_lookup a (APPEND h1 h2) = if a < heap_length h1 then heap_lookup a h1 else heap_lookup (a - heap_length h1) h2 := by
  hol4 ⟨⟩ (rw_ [heap_lookup_APPEND2]
  \\ simp_ [heap_lookup_APPEND1])

/- HOL4: ∀xs f. LENGTH (ADDR_MAP f xs) = LENGTH xs -/
theorem LENGTH_ADDR_MAP {α : Type} [Nonempty α] (xs : List (heap_address α)) (f : Nat → Nat) :
    LENGTH (ADDR_MAP f xs) = LENGTH xs := by
  hol4 ⟨xs f⟩ (Induct
  \\ TRY (Cases_on h)
  \\ rw_ [ADDR_MAP_def])

/- HOL4: ∀xs n f. n < LENGTH xs ⇒ (ADDR_MAP f xs)❲n❳ = ADDR_APPLY f xs❲n❳ -/
theorem EL_ADDR_MAP {α : Type} [Nonempty α] (xs : List (heap_address α)) (n : Nat) (f : Nat → Nat) :
    n < LENGTH xs → EL n (ADDR_MAP f xs) = ADDR_APPLY f (EL n xs) := by
  hol4 ⟨xs n f⟩ (Induct
  \\ fs []
  \\ Cases_on n
  \\ Cases_on h
  \\ fs [ADDR_MAP_def, ADDR_APPLY_def])
hol4_add_simps «LIST_REL_def»

/- HOL4: ∀ck w refs x f tf heap1.
    v_inv conf w refs (x,f,tf,heap1) ∧ gc_related g heap1 heap2 ∧ (∀ptr u. x = Pointer ptr u ⇒ ptr ∈ FDOM g) ⇒
    v_inv_ck ck conf w refs (ADDR_APPLY (FAPPLY g) x,g f_o_f f,g f_o_f tf,heap2) ∧ EVERY (λn. n ∉ evaluated_thunk_ptr refs ⇒ f⟨n⟩ ∈ FDOM g) (get_refs w) -/
theorem v_inv_related_lemma {α : Type} [Nonempty α] (conf : config) (g : fmap Nat Nat) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ck : Nat) (w : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    (v_inv conf w refs (x, f, tf, heap1) ∧
        gc_related g heap1 heap2 ∧ ∀ (ptr : Nat) (u : word_loc α), x = heap_address.Pointer ptr u → IN ptr (FDOM g)) →
      v_inv_ck ck conf w refs (ADDR_APPLY (FAPPLY g) x, f_o_f g f, f_o_f g tf, heap2) ∧
        EVERY (fun n => ¬IN n (evaluated_thunk_ptr refs) → IN (FAPPLY f n) (FDOM g)) (get_refs w) := by replayed

/- HOL4: ∀w x f tf.
    gc_related g heap1 heap2 ∧ (∀ptr u. x = Pointer ptr u ⇒ ptr ∈ FDOM g) ∧ v_inv conf w refs (x,f,tf,heap1) ⇒
    v_inv conf w refs (ADDR_APPLY (FAPPLY g) x,g f_o_f f,g f_o_f tf,heap2) ∧ EVERY (λn. n ∉ evaluated_thunk_ptr refs ⇒ f⟨n⟩ ∈ FDOM g) (get_refs w) -/
theorem v_inv_related {α : Type} [Nonempty α] (g : fmap Nat Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (refs : spt (ref v)) (w : v) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) :
    gc_related g heap1 heap2 ∧
        (∀ (ptr : Nat) (u : word_loc α), x = heap_address.Pointer ptr u → IN ptr (FDOM g)) ∧
          v_inv conf w refs (x, f, tf, heap1) →
      v_inv conf w refs (ADDR_APPLY (FAPPLY g) x, f_o_f g f, f_o_f g tf, heap2) ∧
        EVERY (fun n => ¬IN n (evaluated_thunk_ptr refs) → IN (FAPPLY f n) (FDOM g)) (get_refs w) := by replayed

/- HOL4: ∀zs l. LIST_REL P (ADDR_MAP g zs) l ⇔ LIST_REL (λx y. P (ADDR_APPLY g x) y) zs l -/
theorem EVERY2_ADDR_MAP {β α : Type} [Nonempty β] [Nonempty α] (P : heap_address α → β → Prop) (g : Nat → Nat) (zs : List (heap_address α)) (l : List β) :
    LIST_REL P (ADDR_MAP g zs) l = LIST_REL (fun x y => P (ADDR_APPLY g x) y) zs l := by replayed

/- HOL4: gc_related g heap1 heap2 ∧ bc_ref_inv conf n refs (f,tf,heap1,be) ∧ f⟨n⟩ ∈ FDOM g ⇒ bc_ref_inv conf n refs (g f_o_f f,g f_o_f tf,heap2,be) -/
theorem bc_ref_inv_related {α : Type} [Nonempty α] (g : fmap Nat Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (n : Nat) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (be : Prop) :
    gc_related g heap1 heap2 ∧ bc_ref_inv conf n refs (f, tf, heap1, be) ∧ IN (FAPPLY f n) (FDOM g) →
      bc_ref_inv conf n refs (f_o_f g f, f_o_f g tf, heap2, be) := by replayed

/- HOL4: ∀heap1 heap2.
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap) heap1 heap2 ⇒
    ∀a. isSomeDataElement (heap_lookup a heap1) ⇔ isSomeDataElement (heap_lookup a heap2) -/
theorem gc_heap_inline_rel_heap_lookup {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (heap : List (heap_element α (tag × List γ))) (heap1 : List (heap_element α β)) (heap2 : List (heap_element α β)) :
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap) heap1 heap2 →
      ∀ (a : Nat), (isSomeDataElement (heap_lookup a heap1)) = (isSomeDataElement (heap_lookup a heap2)) := by replayed

/- HOL4: ThunkBlock ev x ≠ Bignum i ∧ ThunkBlock ev x ≠ Word64Rep (:α) w ∧ ThunkBlock ev x ≠ BlockRep n xs ∧ ThunkBlock ev x ≠ RefBlock zs ∧
  ThunkBlock ev x ≠ Bytes be flag bs ys -/
theorem ThunkBlock_not_EQ {ε δ α γ β : Type} [Nonempty ε] [Nonempty δ] [Nonempty α] [Nonempty γ] [Nonempty β] (ev : thunk_mode) (x : heap_address (word_loc β)) (i : Int) (w : word (Fin 64)) (n : Nat) (xs : List (heap_address (word_loc β))) (zs : List (heap_address (word_loc β))) (be : Prop) (flag : Prop) (bs : List (word (Fin 8))) (ys : List (word β)) :
    ¬(ThunkBlock ev x : heap_element (word_loc β) (tag × List (word_loc γ))) = Bignum i ∧
      ¬(ThunkBlock ev x : heap_element (word_loc β) (tag × List (word_loc α))) = Word64Rep α w ∧
        ¬(ThunkBlock ev x : heap_element (word_loc β) (tag × List δ)) = BlockRep n xs ∧
          ¬(ThunkBlock ev x : heap_element (word_loc β) (tag × List ε)) = RefBlock zs ∧
            ¬ThunkBlock ev x = Bytes be flag bs ys := by
  hol4 ⟨⟩ (simp_ [ThunkBlock_def, Bignum_def, Word64Rep_def, BlockRep_def, RefBlock_def, Bytes_def]
  \\ pairarg_tac
  \\ rw_ [])

/- HOL4: ∀heap1 heap2.
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel base) heap1 heap2 ⇒
    ∀ptr.
      heap_lookup ptr heap1 = SOME (DataElement xs n d) ⇒
      ∃ys. heap_lookup ptr heap2 = SOME (DataElement ys n d) ∧ LIST_REL (gc_inline_rel dest_evaluated_thunk_rel base) xs ys -/
theorem LIST_REL_gc_heap_inline_DataElement {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (base : List (heap_element α (tag × List γ))) (xs : List (heap_address α)) (n : Nat) (d : β) (heap1 : List (heap_element α β)) (heap2 : List (heap_element α β)) :
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel base) heap1 heap2 →
      ∀ (ptr : Nat),
        heap_lookup ptr heap1 = some (heap_element.DataElement xs n d) →
          ∃ ys,
            heap_lookup ptr heap2 = some (heap_element.DataElement ys n d) ∧
              LIST_REL (gc_inline_rel dest_evaluated_thunk_rel base) xs ys := by replayed

/- HOL4: ∀ck v refs x1 x2 f tf heap1 heap2.
    v_inv conf v refs (x1,f,tf,heap1) ⇒
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap1) heap1 heap2 ∧
    (∀n. n ∈ FDOM f ∧ reachable_refs [v] refs n ⇒ bc_ref_inv conf n refs (f,tf,heap1,be)) ∧ gc_inline_rel dest_evaluated_thunk_rel heap1 x1 x2 ⇒
    v_inv_ck ck conf v refs (x2,f,tf,heap2) -/
theorem gc_heap_inline_rel_v_inv_lemma {α : Type} [Nonempty α] (conf : config) (be : Prop) (ck : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x1 : heap_address (word_loc α)) (x2 : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v refs (x1, f, tf, heap1) →
      LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap1) heap1 heap2 ∧
          (∀ (n : Nat), IN n (FDOM f) ∧ reachable_refs [v] refs n → bc_ref_inv conf n refs (f, tf, heap1, be)) ∧
            gc_inline_rel dest_evaluated_thunk_rel heap1 x1 x2 →
        v_inv_ck ck conf v refs (x2, f, tf, heap2) := by replayed

/- HOL4: LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap1) heap1 heap2 ∧
  (∀n. n ∈ FDOM f ∧ reachable_refs [v] refs n ⇒ bc_ref_inv conf n refs (f,tf,heap1,be)) ∧ v_inv conf v refs (x1,f,tf,heap1) ∧
  gc_inline_rel dest_evaluated_thunk_rel heap1 x1 x2 ⇒
  v_inv conf v refs (x2,f,tf,heap2) -/
theorem gc_heap_inline_rel_v_inv {α : Type} [Nonempty α] (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (f : fmap Nat Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (conf : config) (tf : fmap Nat Nat) (be : Prop) (x1 : heap_address (word_loc α)) (x2 : heap_address (word_loc α)) :
    LIST_REL (gc_heap_inline_rel dest_evaluated_thunk_rel heap1) heap1 heap2 ∧
        (∀ (n : Nat), IN n (FDOM f) ∧ reachable_refs [v] refs n → bc_ref_inv conf n refs (f, tf, heap1, be)) ∧
          v_inv conf v refs (x1, f, tf, heap1) ∧ gc_inline_rel dest_evaluated_thunk_rel heap1 x1 x2 →
      v_inv conf v refs (x2, f, tf, heap2) := by replayed

/- HOL4: gc_inline dest_evaluated_thunk_rel (roots1,heap1) (roots2,heap2) ∧ bc_stack_ref_inv conf ts stack refs (roots1,heap1,be) ⇒
  bc_stack_ref_inv conf ts stack refs (roots2,heap2,be) -/
theorem bc_stack_ref_inv_gc_inline {α : Type} [Nonempty α] (roots1 : List (heap_address (word_loc α))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots2 : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (ts : Nat) (stack : List v) (refs : spt (ref v)) (be : Prop) :
    gc_inline dest_evaluated_thunk_rel (roots1, heap1) (roots2, heap2) ∧
        bc_stack_ref_inv conf ts stack refs (roots1, heap1, be) →
      bc_stack_ref_inv conf ts stack refs (roots2, heap2, be) := by replayed

/- HOL4: gc_related_roots_heap g (roots1,heap1) (roots2,heap2) ∧ bc_stack_ref_inv conf ts stack refs (roots1,heap1,be) ⇒
  bc_stack_ref_inv conf ts stack refs (roots2,heap2,be) -/
theorem bc_stack_ref_inv_gc_related_roots_heap {α : Type} [Nonempty α] (g : fmap Nat Nat) (roots1 : List (heap_address (word_loc α))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots2 : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (ts : Nat) (stack : List v) (refs : spt (ref v)) (be : Prop) :
    gc_related_roots_heap g (roots1, heap1) (roots2, heap2) ∧ bc_stack_ref_inv conf ts stack refs (roots1, heap1, be) →
      bc_stack_ref_inv conf ts stack refs (roots2, heap2, be) := by replayed

/- HOL4: gc_inline_related dest_evaluated_thunk_rel g (roots1,heap1) (roots2,heap2) ∧ bc_stack_ref_inv conf ts stack refs (roots1,heap1,be) ⇒
  bc_stack_ref_inv conf ts stack refs (roots2,heap2,be) -/
theorem bc_stack_ref_inv_related {α : Type} [Nonempty α] (g : fmap Nat Nat) (roots1 : List (heap_address (word_loc α))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (roots2 : List (heap_address (word_loc α))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (ts : Nat) (stack : List v) (refs : spt (ref v)) (be : Prop) :
    gc_inline_related dest_evaluated_thunk_rel g (roots1, heap1) (roots2, heap2) ∧
        bc_stack_ref_inv conf ts stack refs (roots1, heap1, be) →
      bc_stack_ref_inv conf ts stack refs (roots2, heap2, be) := by
  hol4 ⟨⟩ (rw_ [gc_inline_related_def]
  \\ metis_tac [bc_stack_ref_inv_gc_inline, bc_stack_ref_inv_gc_related_roots_heap])

/- HOL4: data_up_to (heap_length xs) (xs ++ ys) ⇔ EVERY isDataElement xs -/
theorem data_up_to_APPEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    data_up_to (heap_length xs) (APPEND xs ys) = EVERY isDataElement xs := by
  hol4 ⟨⟩ (fs [data_up_to_def, heap_split_APPEND_if, heap_split_0])
attribute [hol_ss] data_up_to_APPEND

/- HOL4: x ∈ reachable_addresses roots heap ⇔ ∃t x'. MEM (Pointer x' t) roots ∧ (gc_edge heap)꙳ x' x -/
theorem IN_reachable_addresses {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : Nat) (roots : List (heap_address α)) (heap : List (heap_element β γ)) :
    IN x (reachable_addresses roots heap) =
      ∃ t x', MEM (heap_address.Pointer x' t) roots ∧ RTC (gc_edge heap) x' x := by replayed

/- HOL4: k ∈ reachable_addresses roots heap ∧ gc_related f heap heap2 ∧ reachable_addresses roots heap ⊆ FDOM f ⇒
  f⟨k⟩ ∈ reachable_addresses (ADDR_MAP (FAPPLY f) roots) heap2 -/
theorem reachable_addresses_related {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (roots : List (heap_address α)) (heap : List (heap_element β γ)) (f : fmap Nat Nat) (heap2 : List (heap_element β γ)) :
    IN k (reachable_addresses roots heap) ∧ gc_related f heap heap2 ∧ SUBSET (reachable_addresses roots heap) (FDOM f) →
      IN (FAPPLY f k) (reachable_addresses (ADDR_MAP (FAPPLY f) roots) heap2) := by replayed

/- HOL4: FDOM f = reachable_addresses roots heap ∧ FRANGE f = {a | isSomeDataElement (heap_lookup a heap2)} ∧
  gc_related f heap heap2 ⇒
  all_reachable_from_roots (ADDR_MAP (FAPPLY f) roots) heap2 -/
theorem IMP_all_reachable_from_roots {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f : fmap Nat Nat) (roots : List (heap_address α)) (heap : List (heap_element β γ)) (heap2 : List (heap_element β γ)) :
    FDOM f = reachable_addresses roots heap ∧
        (FRANGE f = GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap2))) ∧ gc_related f heap heap2 →
      all_reachable_from_roots (ADDR_MAP (FAPPLY f) roots) heap2 := by replayed

/- HOL4: heap_lookup a (heap ++ heap_expand n) = SOME (DataElement ys l d) ⇔ heap_lookup a heap = SOME (DataElement ys l d) -/
theorem heap_lookup_expand_eq_SOME {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (heap : List (heap_element α β)) (n : Nat) (ys : List (heap_address α)) (l : Nat) (d : β) :
    (heap_lookup a (APPEND heap (heap_expand n)) = some (heap_element.DataElement ys l d)) =
      (heap_lookup a heap = some (heap_element.DataElement ys l d)) := by
  hol4 ⟨⟩ (fs [heap_lookup_APPEND]
  \\ Cases_on (heap_lookup a heap)
  \\ fs []
  \\ rw_ []
  \\ imp_res_tac gc_shared.heap_lookup_LESS
  \\ fs []
  \\ rw_ [heap_lookup_def, heap_expand_def])

/- HOL4: isSomeDataElement (heap_lookup a (heap ++ heap_expand n)) ⇔ isSomeDataElement (heap_lookup a heap) -/
theorem isSomeDataElement_heap_lookup {β α : Type} (a : Nat) (heap : List (heap_element α β)) (n : Nat) :
    isSomeDataElement (heap_lookup a (APPEND heap (heap_expand n))) = isSomeDataElement (heap_lookup a heap) := by
  induction heap generalizing a with
  | nil => cases n <;> cases a <;> simp [APPEND, heap_expand, heap_lookup, isSomeDataElement]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, heap_lookup]
    split
    · rfl
    split
    · rfl
    exact ih _

/- HOL4: gc_related f heap (heap2 ++ heap_expand n) ⇔ gc_related f heap heap2 -/
theorem gc_related_APPEND_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (f : fmap Nat Nat) (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (n : Nat) :
    gc_related f heap (APPEND heap2 (heap_expand n)) = gc_related f heap heap2 := by
  hol4 ⟨⟩ (fs [gc_related_def, isSomeDataElement_heap_lookup, heap_lookup_expand_eq_SOME])

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ conf.gc_kind = Simple ⇒
  ∃roots2 heap2 a2.
    full_gc (roots,heap,limit) = (roots2,heap2,a2,T) ∧
    abs_ml_inv conf stack refs (roots2,heap2 ++ heap_expand (limit − a2),be,a2,limit − a2,0,gens) limit ts ∧
    heap_length heap2 = a2 ∧ heap_length (heap_filter (reachable_addresses roots heap) heap) = heap_length heap2 ∧
    all_reachable_from_roots roots2 (heap2 ++ heap_expand (limit − a2)) ∧ EVERY isDataElement heap2 -/
theorem full_gc_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        data_to_word.recordtype.config.seldef.gc_kind conf = Simple →
      ∃ roots2 heap2 a2,
        full_gc (roots, heap, limit) = (roots2, heap2, a2, True) ∧
          abs_ml_inv conf stack refs (roots2, APPEND heap2 (heap_expand (limit - a2)), be, a2, limit - a2, 0, gens) limit
              ts ∧
            heap_length heap2 = a2 ∧
              heap_length (heap_filter (reachable_addresses roots heap) heap) = heap_length heap2 ∧
                all_reachable_from_roots roots2 (APPEND heap2 (heap_expand (limit - a2))) ∧ EVERY isDataElement heap2 := by replayed

/- HOL4: gc_move cc s x = (x1,s1) ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ∧ EVERY isDataElement s.h2 ∧ EVERY (λx. ¬isRef x) s.h2 ∧ EVERY isRef s.r4 ⇒
  EVERY isDataElement s1.h2 ∧ EVERY (λx. ¬isRef x) s1.h2 ∧ EVERY isRef s1.r4 -/
theorem gc_move_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (cc : gen_gc_conf (tag × β)) (s : gc_state α (tag × β)) (x : heap_address α) (x1 : heap_address α) (s1 : gc_state α (tag × β)) :
    gc_move cc s x = (x1, s1) ∧
        (∀ (t : tag) (r : β), gen_gc_conf.isRef cc (t, r) = isMutTag t) ∧
          EVERY isDataElement (gc_state.h2 s) ∧ EVERY (fun x => ¬isRef x) (gc_state.h2 s) ∧ EVERY isRef (gc_state.r4 s) →
      EVERY isDataElement (gc_state.h2 s1) ∧ EVERY (fun x => ¬isRef x) (gc_state.h2 s1) ∧ EVERY isRef (gc_state.r4 s1) := by replayed

/- HOL4: ∀x x1 s s1.
    gc_move_list cc s x = (x1,s1) ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ∧ EVERY isDataElement s.h2 ∧ EVERY (λx. ¬isRef x) s.h2 ∧ EVERY isRef s.r4 ⇒
    EVERY isDataElement s1.h2 ∧ EVERY (λx. ¬isRef x) s1.h2 ∧ EVERY isRef s1.r4 -/
theorem gc_move_list_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (cc : gen_gc_conf (tag × β)) (x : List (heap_address α)) (x1 : List (heap_address α)) (s : gc_state α (tag × β)) (s1 : gc_state α (tag × β)) :
    gc_move_list cc s x = (x1, s1) ∧
        (∀ (t : tag) (r : β), gen_gc_conf.isRef cc (t, r) = isMutTag t) ∧
          EVERY isDataElement (gc_state.h2 s) ∧ EVERY (fun x => ¬isRef x) (gc_state.h2 s) ∧ EVERY isRef (gc_state.r4 s) →
      EVERY isDataElement (gc_state.h2 s1) ∧ EVERY (fun x => ¬isRef x) (gc_state.h2 s1) ∧ EVERY isRef (gc_state.r4 s1) := by replayed

/- HOL4: ∀cc s s1.
    gc_move_refs cc s = s1 ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ∧ EVERY isDataElement (s.h1 ++ s.h2) ∧ EVERY (λx. ¬isRef x) (s.h1 ++ s.h2) ∧
    EVERY isRef (s.r1 ++ s.r2 ++ s.r3 ++ s.r4) ⇒
    EVERY isDataElement (s1.h1 ++ s1.h2) ∧ EVERY (λx. ¬isRef x) (s1.h1 ++ s1.h2) ∧ EVERY isRef (s1.r1 ++ s1.r2 ++ s1.r3 ++ s1.r4) -/
theorem gc_move_refs_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (cc : gen_gc_conf (tag × α)) (s : gc_state β (tag × α)) (s1 : gc_state β (tag × α)) :
    gc_move_refs cc s = s1 ∧
        (∀ (t : tag) (r : α), gen_gc_conf.isRef cc (t, r) = isMutTag t) ∧
          EVERY isDataElement (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
            EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
              EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s) (gc_state.r2 s)) (gc_state.r3 s)) (gc_state.r4 s)) →
      EVERY isDataElement (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
        EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
          EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s1) (gc_state.r2 s1)) (gc_state.r3 s1)) (gc_state.r4 s1)) := by replayed

/- HOL4: ∀cc s s1.
    gc_move_data cc s = s1 ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ∧ EVERY (λx. ¬isRef x) (s.h1 ++ s.h2) ∧ EVERY isDataElement (s.h1 ++ s.h2) ∧
    EVERY isRef (s.r1 ++ s.r2 ++ s.r3 ++ s.r4) ⇒
    EVERY isDataElement (s1.h1 ++ s1.h2) ∧ EVERY (λx. ¬isRef x) (s1.h1 ++ s1.h2) ∧ EVERY isRef (s1.r1 ++ s1.r2 ++ s1.r3 ++ s1.r4) -/
theorem gc_move_data_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (cc : gen_gc_conf (tag × α)) (s : gc_state β (tag × α)) (s1 : gc_state β (tag × α)) :
    gc_move_data cc s = s1 ∧
        (∀ (t : tag) (r : α), gen_gc_conf.isRef cc (t, r) = isMutTag t) ∧
          EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
            EVERY isDataElement (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
              EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s) (gc_state.r2 s)) (gc_state.r3 s)) (gc_state.r4 s)) →
      EVERY isDataElement (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
        EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
          EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s1) (gc_state.r2 s1)) (gc_state.r3 s1)) (gc_state.r4 s1)) := by replayed

/- HOL4: ∀clock cc s s1.
    gc_move_loop cc s clock = s1 ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ∧ EVERY isDataElement (s.h1 ++ s.h2) ∧ EVERY (λx. ¬isRef x) (s.h1 ++ s.h2) ∧
    EVERY isRef (s.r1 ++ s.r2 ++ s.r3 ++ s.r4) ⇒
    EVERY isDataElement (s1.h1 ++ s1.h2) ∧ EVERY (λx. ¬isRef x) (s1.h1 ++ s1.h2) ∧ EVERY isRef (s1.r1 ++ s1.r2 ++ s1.r3 ++ s1.r4) -/
theorem gc_move_loop_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (clock : Nat) (cc : gen_gc_conf (tag × α)) (s : gc_state β (tag × α)) (s1 : gc_state β (tag × α)) :
    gc_move_loop cc s clock = s1 ∧
        (∀ (t : tag) (r : α), gen_gc_conf.isRef cc (t, r) = isMutTag t) ∧
          EVERY isDataElement (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
            EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
              EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s) (gc_state.r2 s)) (gc_state.r3 s)) (gc_state.r4 s)) →
      EVERY isDataElement (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
        EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) ∧
          EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s1) (gc_state.r2 s1)) (gc_state.r3 s1)) (gc_state.r4 s1)) := by replayed

/- HOL4: ∀cc roots heap.
    gen_gc cc (roots,heap) = (roots1,s) ∧ (∀t r. cc.isRef (t,r) ⇔ isMutTag t) ⇒
    EVERY (λx. ¬isRef x) (s.h1 ++ s.h2) ∧ EVERY isDataElement (s.h1 ++ s.h2) ∧ EVERY isRef (s.r1 ++ s.r2 ++ s.r3 ++ s.r4) -/
theorem gen_gc_data_refs_split {β α : Type} [Nonempty β] [Nonempty α] (roots1 : List (heap_address β)) (s : gc_state β (tag × α)) (cc : gen_gc_conf (tag × α)) (roots : List (heap_address β)) (heap : List (heap_element β (tag × α))) :
    (gen_gc cc (roots, heap) = (roots1, s) ∧ ∀ (t : tag) (r : α), gen_gc_conf.isRef cc (t, r) = isMutTag t) →
      EVERY (fun x => ¬isRef x) (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
        EVERY isDataElement (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
          EVERY isRef (APPEND (APPEND (APPEND (gc_state.r1 s) (gc_state.r2 s)) (gc_state.r3 s)) (gc_state.r4 s)) := by replayed

/- HOL4: EVERY (λx. ¬isRef x) (heap_expand n) -/
theorem heap_expand_not_isRef {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) :
    EVERY (fun (x : heap_element α (tag × β)) => ¬isRef x) (heap_expand n) := by
  hol4 ⟨⟩ (Induct_on n
  \\ fs [isRef_def, heap_expand_def])

/- HOL4: heap_ok (h ++ heap_expand n ++ r) l ⇒
  gen_state_ok (heap_length h) (n + heap_length h) (h ++ heap_expand n ++ r) (reset_gens conf (heap_length h)) -/
theorem gen_state_ok_reset {α β : Type} [Nonempty α] [Nonempty β] (h : List (heap_element α β)) (n : Nat) (r : List (heap_element α β)) (l : Nat) (conf : config) :
    heap_ok (APPEND (APPEND h (heap_expand n)) r) l →
      gen_state_ok (heap_length h) (n + heap_length h) (APPEND (APPEND h (heap_expand n)) r)
        (reset_gens conf (heap_length h)) := by replayed

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  ∃roots2 state2.
    gen_gc (make_gc_conf limit) (roots,heap) = (roots2,state2) ∧
    abs_ml_inv conf stack refs
      (roots2,state2.h1 ++ heap_expand state2.n ++ state2.r1,be,state2.a,state2.n,0,reset_gens conf state2.a) limit ts ∧
    state2.ok ∧ heap_length (state2.h1 ++ state2.r1) = heap_length (heap_filter (reachable_addresses roots heap) heap) ∧
    EVERY isDataElement state2.h1 ∧ EVERY isDataElement state2.r1 ∧
    all_reachable_from_roots roots2 (state2.h1 ++ heap_expand state2.n ++ state2.r1) -/
theorem gen_gc_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts →
      ∃ roots2 state2,
        gen_gc (make_gc_conf limit) (roots, heap) = (roots2, state2) ∧
          abs_ml_inv conf stack refs
              (roots2, APPEND (APPEND (gc_state.h1 state2) (heap_expand (gc_state.n state2))) (gc_state.r1 state2), be,
                gc_state.a state2, gc_state.n state2, 0, reset_gens conf (gc_state.a state2))
              limit ts ∧
            gc_state.ok state2 ∧
              heap_length (APPEND (gc_state.h1 state2) (gc_state.r1 state2)) =
                  heap_length (heap_filter (reachable_addresses roots heap) heap) ∧
                EVERY isDataElement (gc_state.h1 state2) ∧
                  EVERY isDataElement (gc_state.r1 state2) ∧
                    all_reachable_from_roots roots2
                      (APPEND (APPEND (gc_state.h1 state2) (heap_expand (gc_state.n state2))) (gc_state.r1 state2)) := by replayed

/- HOL4: ∀heap n1 n2 h1 h2 h3 h4.
    heap_split n2 heap = SOME (h3,h4) ∧ heap_split n1 heap = SOME (h1,h2) ∧ n1 ≤ n2 ⇒
    ∃m. h2 = m ++ h4 ∧ h3 = h1 ++ m ∧ heap = h1 ++ m ++ h4 ∧ heap_split (n2 − heap_length h1) h2 = SOME (m,h4) -/
theorem heap_split_heap_split {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n1 : Nat) (n2 : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (h3 : List (heap_element α β)) (h4 : List (heap_element α β)) :
    heap_split n2 heap = some (h3, h4) ∧ heap_split n1 heap = some (h1, h2) ∧ n1 ≤ n2 →
      ∃ m,
        h2 = APPEND m h4 ∧
          h3 = APPEND h1 m ∧ heap = APPEND (APPEND h1 m) h4 ∧ heap_split (n2 - heap_length h1) h2 = some (m, h4) := by replayed

/- HOL4: ∀heap n x. heap_split n heap = SOME x ⇒ n ≤ heap_length heap -/
theorem heap_split_LESS_EQ {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) (x : List (heap_element α β) × List (heap_element α β)) :
    heap_split n heap = some x → n ≤ heap_length heap := by
  hol4 ⟨heap n x⟩ (Induct
  \\ fs [heap_split_def]
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ rveq
  \\ res_tac
  \\ fs [heap_length_def])

/- HOL4: ∀x. EVERY (λx. ¬isRef x) (heap_expand x) -/
theorem isRef_heap_expand {β α : Type} [Nonempty β] [Nonempty α] (x : Nat) :
    EVERY (fun (x : heap_element α (tag × β)) => ¬isRef x) (heap_expand x) := by replayed

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ has_gen gens ∧ conf.gc_kind = Generational xs ⇒
  ∃roots2 state2.
    partial_gc (make_partial_conf (make_gc_conf limit) gens (a + (sp + sp1))) (roots,heap) = (roots2,state2) ∧
    abs_ml_inv conf stack refs
      (roots2,state2.old ++ state2.h1 ++ heap_expand state2.n ++ state2.r1,be,state2.a,state2.n,0,
       reset_gens conf state2.a) limit ts ∧ state2.ok -/
theorem gen_gc_partial_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs : List Nat) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        has_gen gens ∧ data_to_word.recordtype.config.seldef.gc_kind conf = Generational xs →
      ∃ roots2 state2,
        partial_gc (make_partial_conf (make_gc_conf limit) gens (a + (sp + sp1))) (roots, heap) = (roots2, state2) ∧
          abs_ml_inv conf stack refs
              (roots2,
                APPEND (APPEND (APPEND (gc_state.old state2) (gc_state.h1 state2)) (heap_expand (gc_state.n state2)))
                  (gc_state.r1 state2),
                be, gc_state.a state2, gc_state.n state2, 0, reset_gens conf (gc_state.a state2))
              limit ts ∧
            gc_state.ok state2 := by replayed

/- HOL4: data_pointers (heap ++ heap_expand n) = data_pointers heap -/
theorem data_pointers_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) :
    data_pointers (APPEND heap (heap_expand n)) = data_pointers heap := by
  hol4 ⟨⟩ (Induct_on heap
  \\ fs [data_pointers_def]
  \\ rw_ [heap_expand_def, data_pointers_def]
  \\ Cases_on h
  \\ rw_ [heap_expand_def, data_pointers_def]
  \\ fs [MAP_MAP_o, o_DEF, lookup_len_def, heap_lookup_def, el_length_def]
  \\ fs [heap_expand_def, data_pointers_def])

/- HOL4: data_length (heap ++ heap_expand n) = data_length heap -/
theorem data_length_APPEND_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) :
    data_length (APPEND heap (heap_expand n)) = data_length heap := by
  hol4 ⟨⟩ (fs [data_length_def, data_pointers_heap_expand]
  \\ Induct_on heap
  \\ fs [data_length_def, data_pointers_def]
  \\ rw_ [heap_expand_def, data_pointers_def]
  \\ Cases_on h
  \\ fs [data_pointers_def, el_length_def]
  \\ fs [MAP_MAP_o, o_DEF, lookup_len_def, heap_lookup_def, el_length_def]
  \\ qmatch_goalsub_abbrev_tac (SUM (MAP f1 _) = SUM (MAP f2 _))
  \\ qmatch_asmsub_abbrev_tac (SUM (MAP g1 _) = SUM (MAP g2 _))
  \\ qsuff_tac (f1 = g1 ∧ f2 = g2)
  \\ fs []
  \\ unabbrev_all_tac
  \\ fs [FUN_EQ_THM, lookup_len_def, heap_expand_def])

/- HOL4: EVERY isDataElement heap ⇒ data_length heap = heap_length heap -/
theorem data_length_heap_length {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) :
    EVERY isDataElement heap → data_length heap = heap_length heap := by replayed

/- HOL4: ∀x xs. data_length (x::xs) = data_length [x] + data_length xs -/
theorem data_length_CONS {α β : Type} [Nonempty α] [Nonempty β] (x : heap_element α β) (xs : List (heap_element α β)) :
    data_length (x :: xs) = data_length [x] + data_length xs := by
  hol4 ⟨x xs⟩ (Cases
  \\ fs [data_length_def, data_pointers_def, el_length_def]
  \\ fs [lookup_len_def, heap_lookup_def]
  \\ fs [MAP_MAP_o, o_DEF]
  \\ fs [lookup_len_def, heap_lookup_def, el_length_def]
  \\ rw_ []
  \\ AP_TERM_TAC
  \\ AP_THM_TAC
  \\ AP_TERM_TAC
  \\ fs [FUN_EQ_THM]
  \\ fs [lookup_len_def])

/- HOL4: ∀xs ys. data_length (xs ++ ys) = data_length xs + data_length ys -/
theorem data_length_APPEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    data_length (APPEND xs ys) = data_length xs + data_length ys := by
  hol4 ⟨xs ys⟩ (Induct
  >- fs [data_length_def, data_pointers_def]
  \\ simp_ []
  \\ once_rewrite_tac [data_length_CONS]
  \\ fs [])

/- HOL4: data_length (heap_expand n) = 0 -/
theorem data_length_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) :
    data_length (heap_expand n : List (heap_element α β)) = 0 := by
  hol4 ⟨⟩ (rw_ [heap_expand_def]
  \\ EVAL_TAC)

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ (do_partial ⇒ has_gen gens) ⇒
  ∃roots2 heap2 gens2 n2 a2.
    gc_combined (make_gc_conf limit) conf.gc_kind (roots,heap,gens,a + sp + sp1,do_partial) =
    (roots2,heap2,a2,n2,gens2,T) ∧ abs_ml_inv conf stack refs (roots2,heap2,be,a2,n2,0,gens2) limit ts ∧
    (conf.gc_kind ≠ None ∧ (conf.gc_kind ≠ Simple ⇒ ¬do_partial) ⇒
     all_reachable_from_roots roots2 heap2 ∧ heap_length heap2 = data_length heap2 + n2) -/
theorem gc_combined_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (do_partial : Prop) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ (do_partial → has_gen gens) →
      ∃ roots2 heap2 gens2 n2 a2,
        gc_combined (make_gc_conf limit) (data_to_word.recordtype.config.seldef.gc_kind conf)
              (roots, heap, gens, a + sp + sp1, do_partial) =
            (roots2, heap2, a2, n2, gens2, True) ∧
          abs_ml_inv conf stack refs (roots2, heap2, be, a2, n2, 0, gens2) limit ts ∧
            (¬data_to_word.recordtype.config.seldef.gc_kind conf = None ∧
                (¬data_to_word.recordtype.config.seldef.gc_kind conf = Simple → ¬do_partial) →
              all_reachable_from_roots roots2 heap2 ∧ heap_length heap2 = data_length heap2 + n2) := by
  hol4 ⟨⟩ (Cases_on (conf.gc_kind)
  \\ fs [gc_combined_def]
  >- (fs [make_gc_conf_def]
   \\ fs [abs_ml_inv_def]
   \\ fs [unused_space_inv_def, gc_kind_inv_def]
   \\ fs [data_up_to_def, heap_split_0])
  >- (pairarg_tac
   \\ fs []
   \\ strip_tac
   \\ drule full_gc_thm
   \\ fs [make_gc_conf_def]
   \\ strip_tac
   \\ rveq
   \\ fs []
   \\ fs [heap_length_APPEND, heap_length_heap_expand, data_length_APPEND_heap_expand, data_length_heap_length])
  \\ CASE_TAC
  >- (pairarg_tac
   \\ fs []
   \\ strip_tac
   \\ rveq
   \\ drule gen_gc_partial_thm
   \\ fs [reset_gens_def])
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ drule gen_gc_thm
  \\ fs [reset_gens_def]
  \\ strip_tac
  \\ fs [data_length_APPEND, data_length_heap_length]
  \\ rewrite_tac [heap_length_APPEND, heap_length_heap_expand, data_length_heap_expand]
  \\ simp_ [ADD_COMM])

/- HOL4: ∀xs y x ys. heap_store (heap_length xs) y (xs ++ x::ys) = (xs ++ y ++ ys,heap_length y = el_length x) -/
theorem heap_store_lemma {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (y : List (heap_element α β)) (x : heap_element α β) (ys : List (heap_element α β)) :
    heap_store (heap_length xs) y (APPEND xs (x :: ys)) = (APPEND (APPEND xs y) ys, heap_length y = el_length x) := by replayed

/- HOL4: isSomeDataElement (heap_lookup n (Unused k::xs)) ⇔ k < n ∧ isSomeDataElement (heap_lookup (n − (k + 1)) xs) -/
theorem isSomeDataElement_heap_lookup_lemma1 {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (k : Nat) (xs : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (heap_element.Unused k :: xs)) =
      (k < n ∧ isSomeDataElement (heap_lookup (n - (k + 1)) xs)) := by
  hol4 ⟨⟩ (rw_ [heap_lookup_def, isSomeDataElement_def, el_length_def, NOT_LESS]
  >- (disj1_tac
   \\ decide_tac)
  \\ hol_have (k < n) by_ decide_tac
  \\ fs [])

/- HOL4: isSomeDataElement (heap_lookup n (heap_expand k ++ xs)) ⇔ k ≤ n ∧ isSomeDataElement (heap_lookup (n − k) xs) -/
theorem isSomeDataElement_heap_lookup_lemma2 {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (k : Nat) (xs : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (APPEND (heap_expand k) xs)) = (k ≤ n ∧ isSomeDataElement (heap_lookup (n - k) xs)) := by replayed

/- HOL4: n ≠ 0 ⇒ (isSomeDataElement (heap_lookup n (x::xs)) ⇔ el_length x ≤ n ∧ isSomeDataElement (heap_lookup (n − el_length x) xs)) -/
theorem isSomeDataElement_heap_lookup_lemma3 {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (x : heap_element α β) (xs : List (heap_element α β)) :
    ¬n = 0 →
      isSomeDataElement (heap_lookup n (x :: xs)) =
        (el_length x ≤ n ∧ isSomeDataElement (heap_lookup (n - el_length x) xs)) := by
  hol4 ⟨⟩ (rw_ [heap_expand_def, heap_lookup_def, isSomeDataElement_def]
  \\ Cases_on (n < el_length x)
  \\ rw_ []
  >- (disj1_tac
   \\ decide_tac)
  \\ hol_have (el_length x ≤ n) by_ decide_tac
  \\ fs [])

/- HOL4: unused_space_inv a sp heap ∧ el_length x ≤ sp ⇒
  ∃heap2.
    heap_store_unused a sp x heap = (heap2,T) ∧ unused_space_inv a (sp − el_length x) heap2 ∧ heap_lookup (a + sp − el_length x) heap2 = SOME x ∧
    ¬isSomeDataElement (heap_lookup (a + sp − el_length x) heap) ∧ heap_length heap2 = heap_length heap ∧
    (¬isForwardPointer x ⇒ FILTER isForwardPointer heap2 = FILTER isForwardPointer heap) ∧
    (∀xs l d. MEM (DataElement xs l d) heap2 ⇔ x = DataElement xs l d ∨ MEM (DataElement xs l d) heap) ∧
    (isDataElement x ⇒ {a | isSomeDataElement (heap_lookup a heap2)} = a + sp − el_length x INSERT {a | isSomeDataElement (heap_lookup a heap)}) ∧
    heap_store_rel heap heap2 -/
theorem IMP_heap_store_unused {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (sp : Nat) (heap : List (heap_element α β)) (x : heap_element α β) :
    unused_space_inv a sp heap ∧ el_length x ≤ sp →
      ∃ heap2,
        heap_store_unused a sp x heap = (heap2, True) ∧
          unused_space_inv a (sp - el_length x) heap2 ∧
            heap_lookup (a + sp - el_length x) heap2 = some x ∧
              ¬isSomeDataElement (heap_lookup (a + sp - el_length x) heap) ∧
                heap_length heap2 = heap_length heap ∧
                  (¬isForwardPointer x → FILTER isForwardPointer heap2 = FILTER isForwardPointer heap) ∧
                    (∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                        MEM (heap_element.DataElement xs l d) heap2 =
                          (x = heap_element.DataElement xs l d ∨
                            MEM (heap_element.DataElement xs l d) heap)) ∧
                      (isDataElement x →
                          (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap2))) =
                            INSERT (a + sp - el_length x) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap)))) ∧
                        heap_store_rel heap heap2 := by replayed

/- HOL4: unused_space_inv a sp heap ∧ el_length x ≤ sp ⇒
  ∃heap2.
    heap_store_unused_alt a sp x heap = (heap2,T) ∧ (isDataElement x ⇒ unused_space_inv (a + el_length x) (sp − el_length x) heap2) ∧
    heap_lookup a heap2 = SOME x ∧ ¬isSomeDataElement (heap_lookup a heap) ∧ heap_length heap2 = heap_length heap ∧
    (¬isForwardPointer x ⇒ FILTER isForwardPointer heap2 = FILTER isForwardPointer heap) ∧
    (∀xs l d. MEM (DataElement xs l d) heap2 ⇔ x = DataElement xs l d ∨ MEM (DataElement xs l d) heap) ∧
    (isDataElement x ⇒ {a | isSomeDataElement (heap_lookup a heap2)} = a INSERT {a | isSomeDataElement (heap_lookup a heap)}) ∧ heap_store_rel heap heap2 -/
theorem IMP_heap_store_unused_alt {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (sp : Nat) (heap : List (heap_element α β)) (x : heap_element α β) :
    unused_space_inv a sp heap ∧ el_length x ≤ sp →
      ∃ heap2,
        heap_store_unused_alt a sp x heap = (heap2, True) ∧
          (isDataElement x → unused_space_inv (a + el_length x) (sp - el_length x) heap2) ∧
            heap_lookup a heap2 = some x ∧
              ¬isSomeDataElement (heap_lookup a heap) ∧
                heap_length heap2 = heap_length heap ∧
                  (¬isForwardPointer x → FILTER isForwardPointer heap2 = FILTER isForwardPointer heap) ∧
                    (∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                        MEM (heap_element.DataElement xs l d) heap2 =
                          (x = heap_element.DataElement xs l d ∨
                            MEM (heap_element.DataElement xs l d) heap)) ∧
                      (isDataElement x →
                          (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap2))) =
                            INSERT a (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap)))) ∧
                        heap_store_rel heap heap2 := by replayed

/- HOL4: heap_store_rel h1 h2 ∧ heap_lookup n h1 = SOME (DataElement ys l d) ⇒ heap_lookup n h2 = SOME (DataElement ys l d) -/
theorem heap_store_rel_lemma {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (n : Nat) (ys : List (heap_address α)) (l : Nat) (d : β) :
    heap_store_rel h1 h2 ∧ heap_lookup n h1 = some (heap_element.DataElement ys l d) →
      heap_lookup n h2 = some (heap_element.DataElement ys l d) := by
  hol4 ⟨⟩ (simp_ [heap_store_rel_def, isSomeDataElement_def]
  \\ metis_tac [])

/- HOL4: ∀ck w refs x f tf heap. v_inv conf w refs (x,f,tf,heap) ⇒ f ⊑ f1 ∧ tf ⊑ tf1 ∧ heap_store_rel heap heap1 ⇒ v_inv_ck ck conf w refs (x,f1,tf1,heap1) -/
theorem v_inv_SUBMAP_lemma {α : Type} [Nonempty α] (conf : config) (f1 : fmap Nat Nat) (tf1 : fmap Nat Nat) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ck : Nat) (w : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf w refs (x, f, tf, heap) →
      SUBMAP f f1 ∧ SUBMAP tf tf1 ∧ heap_store_rel heap heap1 → v_inv_ck ck conf w refs (x, f1, tf1, heap1) := by replayed

/- HOL4: ∀w x. f ⊑ f1 ∧ tf ⊑ tf1 ∧ heap_store_rel heap heap1 ∧ v_inv conf w refs (x,f,tf,heap) ⇒ v_inv conf w refs (x,f1,tf1,heap1) -/
theorem v_inv_SUBMAP {α : Type} [Nonempty α] (f : fmap Nat Nat) (f1 : fmap Nat Nat) (tf : fmap Nat Nat) (tf1 : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (refs : spt (ref v)) (w : v) (x : heap_address (word_loc α)) :
    SUBMAP f f1 ∧ SUBMAP tf tf1 ∧ heap_store_rel heap heap1 ∧ v_inv conf w refs (x, f, tf, heap) →
      v_inv conf w refs (x, f1, tf1, heap1) := by
  hol4 ⟨w x⟩ (metis_tac [v_inv_eq, v_inv_SUBMAP_lemma])

/- HOL4: ∀w x. heap_store_rel heap heap1 ∧ v_inv conf w refs (x,f,tf,heap) ⇒ v_inv conf w refs (x,f,tf,heap1) -/
theorem heap_store_rel_v_inv {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (w : v) (x : heap_address (word_loc α)) :
    heap_store_rel heap heap1 ∧ v_inv conf w refs (x, f, tf, heap) → v_inv conf w refs (x, f, tf, heap1) := by replayed

/- HOL4: heap_store_rel heap heap1 ∧ bc_ref_inv conf n refs (f,tf,heap,be) ⇒ bc_ref_inv conf n refs (f,tf,heap1,be) -/
theorem heap_store_rel_bc_ref_inv {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (n : Nat) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (be : Prop) :
    heap_store_rel heap heap1 ∧ bc_ref_inv conf n refs (f, tf, heap, be) → bc_ref_inv conf n refs (f, tf, heap1, be) := by
  hol4 ⟨⟩ (strip_tac
  \\ namedCases_on (FLOOKUP f n) ["", "ref_addr"]
  \\ gvs [bc_ref_inv_def]
  \\ namedCases_on (lookup n refs) ["", "ref_cell"]
  \\ gvs []
  \\ Cases_on ref_cell
  \\ gvs []
  \\ fs [RefBlock_def, Bytes_def, ThunkBlock_def, BlockRep_def]
  \\ imp_res_tac heap_store_rel_lemma
  \\ fs []
  \\ imp_res_tac heap_store_rel_v_inv
  \\ fs []
  \\ qpat_x_assum (LIST_REL _ _ _) mp_tac
  \\ match_mp_tac EVERY2_mono
  \\ rpt strip_tac
  \\ fs [])

/- HOL4: heap_store_rel heap heap1 ∧ bc_stack_ref_inv conf ts stack refs (roots,heap,be) ⇒ bc_stack_ref_inv conf ts stack refs (roots,heap1,be) -/
theorem heap_store_rel_bc_stack_ref_inv {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap1 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (ts : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (be : Prop) :
    heap_store_rel heap heap1 ∧ bc_stack_ref_inv conf ts stack refs (roots, heap, be) →
      bc_stack_ref_inv conf ts stack refs (roots, heap1, be) := by replayed

/- HOL4: ∀a n heap h1 h2 heap2 x.
    heap_split (a + n) heap = SOME (h1,h2) ∧ heap_store_unused_alt a n x heap = (heap2,T) ∧ unused_space_inv (a + el_length x) (n − el_length x) heap2 ⇒
    ∃h0. h1 = h0 ++ [Unused (n − 1)] ∧ heap = h1 ++ h2 ∧ heap_length h0 = a ∧ heap2 = h0 ++ [x] ++ heap_expand (n − el_length x) ++ h2 -/
theorem heap_store_unused_alt_thm {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (n : Nat) (heap : List (heap_element α β)) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (heap2 : List (heap_element α β)) (x : heap_element α β) :
    heap_split (a + n) heap = some (h1, h2) ∧
        heap_store_unused_alt a n x heap = (heap2, True) ∧ unused_space_inv (a + el_length x) (n - el_length x) heap2 →
      ∃ h0,
        h1 = APPEND h0 [heap_element.Unused (n - 1)] ∧
          heap = APPEND h1 h2 ∧
            heap_length h0 = a ∧ heap2 = APPEND (APPEND (APPEND h0 [x]) (heap_expand (n - el_length x))) h2 := by replayed

/- HOL4: ∀heap heap2 a k x n. heap_store_unused_alt a k x heap = (heap2,T) ∧ n < a ⇒ heap_lookup n heap = heap_lookup n heap2 -/
theorem heap_store_unused_alt_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (a : Nat) (k : Nat) (x : heap_element α β) (n : Nat) :
    heap_store_unused_alt a k x heap = (heap2, True) ∧ n < a → heap_lookup n heap = heap_lookup n heap2 := by replayed

/- HOL4: ∀heap e h1 h2 a y heap2. heap_split e heap = SOME (h1,h2) ∧ heap_store a y heap = (heap2,T) ∧ e ≤ a ⇒ ∃h3. heap_split e heap2 = SOME (h1,h3) -/
theorem heap_split_heap_store {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (e : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (y : List (heap_element α β)) (heap2 : List (heap_element α β)) :
    heap_split e heap = some (h1, h2) ∧ heap_store a y heap = (heap2, True) ∧ e ≤ a →
      ∃ h3, heap_split e heap2 = some (h1, h3) := by replayed

/- HOL4: heap_store_unused_alt a k x heap = (heap2,T) ∧ gen_state_ok a (a + k) heap gens ⇒ gen_state_ok (a + el_length x) (a + k) heap2 gens -/
theorem heap_store_unused_alt_gen_state_ok {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (k : Nat) (x : heap_element α β) (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (gens : gen_state) :
    heap_store_unused_alt a k x heap = (heap2, True) ∧ gen_state_ok a (a + k) heap gens →
      gen_state_ok (a + el_length x) (a + k) heap2 gens := by replayed

/- HOL4: isDataElement (DataElement x1 x2 x3) ∧ isDataElement (BlockRep tag ys1) ∧ isDataElement (Word64Rep (:α) w) ∧
  isDataElement (RefBlock ws) ∧ isDataElement (Bytes y1 y2 y3 y4) ∧ isDataElement (ThunkBlock ev v) ∧
  isDataElement (Bignum i) -/
theorem isDataElement_lemmas {α β γ δ ε φ ζ η iT j κ ι m : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] [Nonempty ζ] [Nonempty η] [Nonempty iT] [Nonempty j] [Nonempty κ] [Nonempty ι] [Nonempty m] (x1 : List (heap_address β)) (x2 : Nat) (x3 : γ) (tag : Nat) (ys1 : List (heap_address δ)) (w : word (Fin 64)) (ws : List (heap_address ζ)) (y1 : Prop) (y2 : Prop) (y3 : List (word (Fin 8))) (y4 : List (word iT)) (ev : thunk_mode) (v : heap_address j) (i : Int) :
    isDataElement (heap_element.DataElement x1 x2 x3) ∧
      isDataElement (BlockRep tag ys1 : heap_element δ (data_to_word_memoryProof.tag × List ε)) ∧
        isDataElement (Word64Rep α w : heap_element φ (data_to_word_memoryProof.tag × List (word_loc α))) ∧
          isDataElement (RefBlock ws : heap_element ζ (data_to_word_memoryProof.tag × List η)) ∧
            isDataElement (Bytes y1 y2 y3 y4) ∧
              isDataElement (ThunkBlock ev v : heap_element j (data_to_word_memoryProof.tag × List κ)) ∧
                isDataElement (Bignum i : heap_element ι (data_to_word_memoryProof.tag × List (word_loc m))) := by
  hol4 ⟨⟩ (rw_ [BlockRep_def, isDataElement_def, Bignum_def, i2mw_def, Word64Rep_def, RefBlock_def, Bytes_def, ThunkBlock_def])
attribute [hol_ss] isDataElement_lemmas

/- HOL4: ∀xs len. xs ≠ [] ⇒ heap_length (list_to_BlockReps conf x len xs) = 3 * LENGTH xs -/
theorem list_to_BlockReps_heap_length {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (x : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (len : Nat) :
    ¬xs = [] →
      heap_length (list_to_BlockReps conf x len xs : List (heap_element (word_loc α) (tag × List β))) =
        (3 : Nat) * LENGTH xs := by
  hol4 ⟨xs len⟩ (Induct
  \\ fs []
  \\ rw_ [list_to_BlockReps_def, el_length_def, BlockRep_def]
  \\ Cases_on xs
  \\ fs [heap_length_def, el_length_def])

/- HOL4: heap_lookup (heap_length h1) (h1 ++ h2) = heap_lookup 0 h2 -/
theorem heap_lookup_heap_length {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_lookup (heap_length h1) (APPEND h1 h2) = heap_lookup 0 h2 := by
  hol4 ⟨⟩ (rw_ [heap_length_def, heap_lookup_def, heap_lookup_APPEND])

/- HOL4: xs ≠ [] ⇒ isSomeDataElement (heap_lookup 0 (list_to_BlockReps conf x len xs)) -/
theorem list_to_BlockReps_heap_lookup_0 {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address (word_loc α))) (conf : config) (x : heap_address (word_loc α)) (len : Nat) :
    ¬xs = [] →
      isSomeDataElement
        (heap_lookup 0 (list_to_BlockReps conf x len xs) : Option (heap_element (word_loc α) (tag × List β))) := by
  hol4 ⟨⟩ (Cases_on xs
  \\ rw_ [list_to_BlockReps_def, BlockRep_def, isSomeDataElement_def]
  \\ CASE_TAC
  \\ fs [heap_lookup_def])

/- HOL4: ∀xs x len. xs ≠ [] ⇒ EVERY isDataElement (list_to_BlockReps conf x len xs) -/
theorem list_to_BlockReps_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (xs : List (heap_address (word_loc α))) (x : heap_address (word_loc α)) (len : Nat) :
    ¬xs = [] → EVERY (isDataElement : heap_element (word_loc α) (tag × List β) → Prop) (list_to_BlockReps conf x len xs) := by replayed

/- HOL4: xs ≠ [] ∧ h1 = list_to_BlockReps conf x len xs ⇒ data_up_to (heap_length h1) (h1 ++ h2) -/
theorem list_to_BlockReps_data_up_to_lem {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address (word_loc α))) (h1 : List (heap_element (word_loc α) (tag × List β))) (conf : config) (x : heap_address (word_loc α)) (len : Nat) (h2 : List (heap_element (word_loc α) (tag × List β))) :
    ¬xs = [] ∧ h1 = list_to_BlockReps conf x len xs → data_up_to (heap_length h1) (APPEND h1 h2) := by replayed

/- HOL4: xs ≠ [] ⇒ data_up_to (heap_length (list_to_BlockReps conf x len xs)) (list_to_BlockReps conf x len xs ++ h2) -/
theorem list_to_BlockReps_data_up_to {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address (word_loc α))) (conf : config) (x : heap_address (word_loc α)) (len : Nat) (h2 : List (heap_element (word_loc α) (tag × List β))) :
    ¬xs = [] →
      data_up_to (heap_length (list_to_BlockReps conf x len xs : List (heap_element (word_loc α) (tag × List β))))
        (APPEND (list_to_BlockReps conf x len xs) h2) := by replayed

/- HOL4: xs ≠ [] ⇒ FILTER isForwardPointer (list_to_BlockReps conf x len xs) = [] -/
theorem list_to_BlockReps_ForwardPointer {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address (word_loc α))) (conf : config) (x : heap_address (word_loc α)) (len : Nat) :
    ¬xs = [] →
      (FILTER isForwardPointer (list_to_BlockReps conf x len xs) : List (heap_element (word_loc α) (tag × List β))) = [] := by
  hol4 ⟨⟩ (rw_ [FILTER_EQ_NIL, EVERY_MEM]
  \\ CCONTR_TAC
  \\ fs []
  \\ imp_res_tac list_to_BlockReps_isDataElement
  \\ Cases_on x'
  \\ fs [isForwardPointer_def, isDataElement_def])

/- HOL4: ∀xs len x conf. xs ≠ [] ⇒ EVERY (λv. ¬isRef v) (list_to_BlockReps conf x len xs) -/
theorem list_to_BlockReps_Ref {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address (word_loc α))) (len : Nat) (x : heap_address (word_loc α)) (conf : config) :
    ¬xs = [] → EVERY (fun (v : heap_element (word_loc α) (tag × List β)) => ¬isRef v) (list_to_BlockReps conf x len xs) := by
  hol4 ⟨xs len x conf⟩ (Induct
  \\ rw_ [list_to_BlockReps_def, BlockRep_def]
  \\ TRY CASE_TAC
  \\ fs [isRef_def, isMutTag_def])

/- HOL4: xs ≠ [] ⇒ list_to_BlockReps conf x len xs ≠ [] -/
theorem list_to_BlockReps_NULL {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address (word_loc α))) (conf : config) (x : heap_address (word_loc α)) (len : Nat) :
    ¬xs = [] → ¬(list_to_BlockReps conf x len xs : List (heap_element (word_loc α) (tag × List β))) = [] := by
  hol4 ⟨⟩ (Cases_on xs
  \\ fs [list_to_BlockReps_def]
  \\ CASE_TAC
  \\ fs [])

/- HOL4: MEM v (list_to_BlockReps conf x len (h::t)) ⇒
  MEM v (list_to_BlockReps conf x (len + 3) t) ∨
  v = BlockRep cons_tag [h; Pointer (len + 3) (Word (ptr_bits conf cons_tag 2))] ∨ v = BlockRep cons_tag [h; x] -/
theorem list_to_BlockReps_MEM {α β : Type} [Nonempty α] [Nonempty β] (v : heap_element (word_loc α) (tag × List β)) (conf : config) (x : heap_address (word_loc α)) (len : Nat) (h : heap_address (word_loc α)) (t : List (heap_address (word_loc α))) :
    MEM v (list_to_BlockReps conf x len (h :: t)) →
      MEM v (list_to_BlockReps conf x (len + 3) t) ∨
        v = BlockRep cons_tag [h, heap_address.Pointer (len + 3) (Word (ptr_bits conf cons_tag 2))] ∨
          v = BlockRep cons_tag [h, x] := by
  hol4 ⟨⟩ (rw_ [list_to_BlockReps_def, BlockRep_def]
  \\ fs []
  \\ Cases_on t
  \\ fs [list_to_BlockReps_def])

/- HOL4: ∀xs len ys l d ptr u.
    (let
       allocd = list_to_BlockReps conf x len xs
     in
       xs ≠ [] ∧ MEM (DataElement ys l d) allocd ∧ MEM (Pointer ptr u) ys ⇒
       Pointer ptr u = x ∨ MEM (Pointer ptr u) xs ∨ ptr < len + heap_length allocd ∧ ptr > len ∧ isSomeDataElement (heap_lookup (ptr − len) allocd)) -/
theorem list_to_BlockReps_Pointer_lem {β α : Type} [Nonempty β] [Nonempty α] (x : heap_address (word_loc α)) (conf : config) (xs : List (heap_address (word_loc α))) (len : Nat) (ys : List (heap_address (word_loc α))) (l : Nat) (d : tag × List β) (ptr : Nat) (u : word_loc α) :
    let allocd := list_to_BlockReps conf x len xs;
    ¬xs = [] ∧
        MEM (heap_element.DataElement ys l d) allocd ∧ MEM (heap_address.Pointer ptr u) ys →
      heap_address.Pointer ptr u = x ∨
        MEM (heap_address.Pointer ptr u) xs ∨
          ptr < len + heap_length allocd ∧ ptr > len ∧ isSomeDataElement (heap_lookup (ptr - len) allocd) := by replayed

/- HOL4: ∀xs len ys l d ptr u.
    xs ≠ [] ∧ MEM (DataElement ys l d) (list_to_BlockReps conf x len xs) ∧ MEM (Pointer ptr u) ys ⇒
    Pointer ptr u = x ∨ MEM (Pointer ptr u) xs ∨
    ptr < len + heap_length (list_to_BlockReps conf x len xs) ∧ ptr > len ∧
    isSomeDataElement (heap_lookup (ptr − len) (list_to_BlockReps conf x len xs)) -/
theorem list_to_BlockReps_Pointer {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (x : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (len : Nat) (ys : List (heap_address (word_loc α))) (l : Nat) (d : tag × List β) (ptr : Nat) (u : word_loc α) :
    ¬xs = [] ∧
        MEM (heap_element.DataElement ys l d) (list_to_BlockReps conf x len xs) ∧
          MEM (heap_address.Pointer ptr u) ys →
      heap_address.Pointer ptr u = x ∨
        MEM (heap_address.Pointer ptr u) xs ∨
          ptr < len + heap_length (list_to_BlockReps conf x len xs : List (heap_element (word_loc α) (tag × List β))) ∧
            ptr > len ∧
              isSomeDataElement
                (heap_lookup (ptr - len) (list_to_BlockReps conf x len xs) :
                  Option (heap_element (word_loc α) (tag × List β))) := by replayed

/- HOL4: ∀xs t r ts. MEM r (get_refs (list_to_v ts t xs)) ⇒ ∃x. (MEM x xs ∨ x = t) ∧ MEM r (get_refs x) -/
theorem list_to_v_get_refs (xs : List v) (t : v) (r : Nat) (ts : Nat) :
    MEM r (get_refs (list_to_v ts t xs)) →
      ∃ x, (MEM x xs ∨ x = t) ∧ MEM r (get_refs x) := by
  hol4 ⟨xs t r ts⟩ (Induct
  \\ rw_ [dataSem.list_to_v_def]
  \\ fs [get_refs_def]
  \\ metis_tac [])

/- HOL4: ∀conf v refs x f tf hs ha hb sp.
    0 < heap_length hs ∧ heap_length hs ≤ sp ∧ v_inv conf v refs (x,f,tf,ha ++ heap_expand sp ++ hb) ⇒
    v_inv conf v refs (x,f,tf,ha ++ hs ++ heap_expand (sp − heap_length hs) ++ hb) -/
theorem v_inv_lemma_2 {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (hs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (sp : Nat) :
    0 < heap_length hs ∧ heap_length hs ≤ sp ∧ v_inv conf v refs (x, f, tf, APPEND (APPEND ha (heap_expand sp)) hb) →
      v_inv conf v refs (x, f, tf, APPEND (APPEND (APPEND ha hs) (heap_expand (sp - heap_length hs))) hb) := by replayed

/- HOL4: ∀ck v refs y x f tf.
    v_inv conf v refs (x,f,tf,ha ++ heap_expand sp ++ hb) ⇒
    0 < heap_length hs ∧ heap_length hs ≤ sp ⇒
    v_inv_ck ck conf v refs (x,f,tf,ha ++ hs ++ heap_expand (sp − heap_length hs) ++ hb) -/
theorem v_inv_lemma {β α : Type} [Nonempty β] (conf : config) (ha : List (heap_element (word_loc β) (tag × List (word_loc β)))) (sp : Nat) (hb : List (heap_element (word_loc β) (tag × List (word_loc β)))) (hs : List (heap_element (word_loc β) (tag × List (word_loc β)))) (ck : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : α) (x : heap_address (word_loc β)) (f : fmap Nat Nat) (tf : fmap Nat Nat) :
    v_inv conf v refs (x, f, tf, APPEND (APPEND ha (heap_expand sp)) hb) →
      0 < heap_length hs ∧ heap_length hs ≤ sp →
        v_inv_ck ck conf v refs (x, f, tf, APPEND (APPEND (APPEND ha hs) (heap_expand (sp - heap_length hs))) hb) := by
  rintro hv ⟨pos, fit⟩
  exact v_inv_lemma_2 conf v refs x f tf hs ha hb sp ⟨pos, fit, hv⟩ ck

/- HOL4: ∀l1 l2.
    0 < heap_length hs ∧ heap_length hs ≤ sp ∧
    LIST_REL (λz y. v_inv conf y refs (z,f,tf,ha ++ heap_expand sp ++ hb)) l1 l2 ⇒
    LIST_REL (λz y. v_inv conf y refs (z,f,tf,ha ++ hs ++ heap_expand (sp − heap_length hs) ++ hb)) l1 l2 -/
theorem v_inv_LIST_REL {α : Type} [Nonempty α] (hs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (sp : Nat) (conf : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (l1 : List (heap_address (word_loc α))) (l2 : List v) :
    0 < heap_length hs ∧
        heap_length hs ≤ sp ∧
          LIST_REL (fun z y => v_inv conf y refs (z, f, tf, APPEND (APPEND ha (heap_expand sp)) hb)) l1 l2 →
      LIST_REL
        (fun z y => v_inv conf y refs (z, f, tf, APPEND (APPEND (APPEND ha hs) (heap_expand (sp - heap_length hs))) hb))
        l1 l2 := by replayed

/- HOL4: ∀n t1 t2 tf k i. t1 < t2 ∧ (∀t. t ∈ FDOM tf ⇒ t < t1) ⇒ t1 ∉ FDOM (bind_each tf t2 k i n) -/
theorem bind_each_MONO (n : Nat) (t1 : Nat) (t2 : Nat) (tf : fmap Nat Nat) (k : Nat) (i : Nat) :
    (t1 < t2 ∧ ∀ (t : Nat), IN t (FDOM tf) → t < t1) → ¬IN t1 (FDOM (bind_each tf t2 k i n)) := by replayed

/- HOL4: ∀n tf ts k i. (∀t. t ∈ FDOM tf ⇒ t < ts) ⇒ tf ⊑ bind_each tf ts k i n -/
theorem bind_each_SUBMAP (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) :
    (∀ (t : Nat), IN t (FDOM tf) → t < ts) → SUBMAP tf (bind_each tf ts k i n) := by replayed

/- HOL4: ∀rs xs t rt ha hb sp ts.
    (let
       hm = list_to_BlockReps conf rt (heap_length ha) rs
     in
       rs ≠ [] ∧ v_inv conf t refs (rt,f,tf,ha ++ heap_expand sp ++ hb) ∧
       LIST_REL (λv x. v_inv conf v refs (x,f,tf,ha ++ heap_expand sp ++ hb)) xs rs ∧ heap_length hm ≤ sp ∧
       (∀t. t ∈ FDOM tf ⇒ t < ts) ⇒
       v_inv conf (list_to_v ts t xs) refs
         (Pointer (heap_length ha) (Word (ptr_bits conf cons_tag 2)),f,bind_each tf ts (heap_length ha) 3 (LENGTH xs),
          ha ++ hm ++ heap_expand (sp − heap_length hm) ++ hb)) -/
theorem v_inv_list_to_v_lem {α : Type} [Nonempty α] (conf : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (rs : List (heap_address (word_loc α))) (xs : List v) (t : v) (rt : heap_address (word_loc α)) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (sp : Nat) (ts : Nat) :
    let hm := list_to_BlockReps conf rt (heap_length ha) rs;
    (¬rs = [] ∧
        v_inv conf t refs (rt, f, tf, APPEND (APPEND ha (heap_expand sp)) hb) ∧
          LIST_REL (fun v x => v_inv conf v refs (x, f, tf, APPEND (APPEND ha (heap_expand sp)) hb)) xs rs ∧
            heap_length hm ≤ sp ∧ ∀ (t : Nat), IN t (FDOM tf) → t < ts) →
      v_inv conf (list_to_v ts t xs) refs
        (heap_address.Pointer (heap_length ha) (Word (ptr_bits conf cons_tag 2)), f,
          bind_each tf ts (heap_length ha) 3 (LENGTH xs),
          APPEND (APPEND (APPEND ha hm) (heap_expand (sp - heap_length hm))) hb) := by replayed

/- HOL4: ∀rs xs t rt ha hb sp ts.
    rs ≠ [] ∧ v_inv conf t refs (rt,f,tf,ha ++ heap_expand sp ++ hb) ∧
    LIST_REL (λv x. v_inv conf v refs (x,f,tf,ha ++ heap_expand sp ++ hb)) xs rs ∧
    heap_length (list_to_BlockReps conf rt (heap_length ha) rs) ≤ sp ∧ (∀t. t ∈ FDOM tf ⇒ t < ts) ⇒
    v_inv conf (list_to_v ts t xs) refs
      (Pointer (heap_length ha) (Word (ptr_bits conf cons_tag 2)),f,bind_each tf ts (heap_length ha) 3 (LENGTH xs),
       ha ++ list_to_BlockReps conf rt (heap_length ha) rs ++
       heap_expand (sp − heap_length (list_to_BlockReps conf rt (heap_length ha) rs)) ++ hb) -/
theorem v_inv_list_to_v {α : Type} [Nonempty α] (conf : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (rs : List (heap_address (word_loc α))) (xs : List v) (t : v) (rt : heap_address (word_loc α)) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (sp : Nat) (ts : Nat) :
    (¬rs = [] ∧
        v_inv conf t refs (rt, f, tf, APPEND (APPEND ha (heap_expand sp)) hb) ∧
          LIST_REL (fun v x => v_inv conf v refs (x, f, tf, APPEND (APPEND ha (heap_expand sp)) hb)) xs rs ∧
            heap_length
                  (list_to_BlockReps conf rt (heap_length ha) rs :
                    List (heap_element (word_loc α) (tag × List (word_loc α)))) ≤
                sp ∧
              ∀ (t : Nat), IN t (FDOM tf) → t < ts) →
      v_inv conf (list_to_v ts t xs) refs
        ((heap_address.Pointer (heap_length ha) (Word (ptr_bits conf cons_tag 2)), f,
            bind_each tf ts (heap_length ha) 3 (LENGTH xs),
            APPEND
              (APPEND (APPEND ha (list_to_BlockReps conf rt (heap_length ha) rs))
                (heap_expand
                  (sp -
                    heap_length
                      (list_to_BlockReps conf rt (heap_length ha) rs :
                        List (heap_element (word_loc α) (tag × List (word_loc α)))))))
              hb) :
          heap_address (word_loc α) ×
            fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α)))) := by replayed

/- HOL4: ∀refs stack ts tag xs. all_ts refs (Block ts tag xs::stack) = ts INSERT all_ts refs (xs ++ stack) -/
theorem all_ts_cons (refs : spt (ref v)) (stack : List v) (ts : Nat) (tag : Nat) (xs : List v) :
    all_ts refs (v.Block ts tag xs :: stack) = INSERT ts (all_ts refs (APPEND xs stack)) := by replayed

/- HOL4: ∀refs stack v. (∀ts tag xs. v ≠ Block ts tag xs) ⇒ all_ts refs (v::stack) = all_ts refs stack -/
theorem all_ts_cons_no_block (refs : spt (ref v)) (stack : List v) (v : dataSem.v) :
    (∀ (ts tag : Nat) (xs : List dataSem.v), ¬v = dataSem.v.Block ts tag xs) →
      all_ts refs (v :: stack) = all_ts refs stack := by
  hol4 ⟨refs stack v⟩ (rw_ [all_ts_def, FUN_EQ_THM]
  \\ eq_tac
  \\ Cases_on v
  \\ rw_ []
  \\ fs [v_all_ts_def, MEM_FLAT, MEM_MAP]
  \\ metis_tac [v_all_ts_def])

/- HOL4: ∀refs stack v t. (∀ts tag xs. v ≠ Block ts tag xs) ∧ t ∈ all_ts refs (v::stack) ⇒ t ∈ all_ts refs stack -/
theorem all_ts_in_no_block (refs : spt (ref v)) (stack : List v) (v : dataSem.v) (t : Nat) :
    (∀ (ts tag : Nat) (xs : List dataSem.v), ¬v = dataSem.v.Block ts tag xs) ∧ IN t (all_ts refs (v :: stack)) →
      IN t (all_ts refs stack) := by
  hol4 ⟨refs stack v t⟩ (rw_ []
  \\ drule all_ts_cons_no_block
  \\ rw_ []
  \\ fs [])

/- HOL4: ∀refs x y. all_ts refs (x ++ y) = all_ts refs x ∪ all_ts refs y -/
theorem all_ts_append (refs : spt (ref v)) (x : List v) (y : List v) :
    all_ts refs (APPEND x y) = UNION (all_ts refs x) (all_ts refs y) := by
  hol4 ⟨refs x y⟩ (rw_ [all_ts_def, FUN_EQ_THM]
  \\ eq_tac
  \\ rw_ []
  \\ fs [v_all_ts_def, MEM_FLAT, MEM_MAP]
  \\ metis_tac [v_all_ts_def])

/- HOL4: ∀refs x xs. all_ts refs (x::xs) = all_ts refs [x] ∪ all_ts refs xs -/
theorem all_ts_head (refs : spt (ref v)) (x : v) (xs : List v) :
    all_ts refs (x :: xs) = UNION (all_ts refs [x]) (all_ts refs xs) := by
  hol4 ⟨refs x xs⟩ (rw_ [GSYM all_ts_append])

/- HOL4: ∀l ts tag xs. MEM (Block ts tag xs) (v_all_vs l) ⇒ ∃x y. v_all_vs l = x ++ Block ts tag xs::v_all_vs xs ++ y -/
theorem v_all_vs_MEM (l : List v) (ts : Nat) (tag : Nat) (xs : List v) :
    MEM (v.Block ts tag xs) (v_all_vs l) →
      ∃ x y, v_all_vs l = APPEND (APPEND x (v.Block ts tag xs :: v_all_vs xs)) y := by replayed

/- HOL4: ∀x y stack refs. x ∈ all_vs refs stack ∧ MEM y (v_all_vs [x]) ⇒ y ∈ all_vs refs stack -/
theorem v_in_all_vs (x : v) (y : v) (stack : List v) (refs : spt (ref v)) :
    IN x (all_vs refs stack) ∧ MEM y (v_all_vs [x]) → IN y (all_vs refs stack) := by replayed

/- HOL4: ∀l ts tag xs. MEM (Block ts tag xs) (v_all_vs l) ⇒ ∃x. MEM x l ∧ MEM (Block ts tag xs) (v_all_vs [x]) -/
theorem v_all_vs_MEM2 (l : List v) (ts : Nat) (tag : Nat) (xs : List v) :
    MEM (v.Block ts tag xs) (v_all_vs l) →
      ∃ x, MEM x l ∧ MEM (v.Block ts tag xs) (v_all_vs [x]) := by
  hol4 ⟨l ts tag xs⟩ (Induct
  \\ rw_ [v_all_vs_def]
  \\ Cases_on h
  \\ fs [v_all_vs_def]
  >- metis_tac []
  >- metis_tac []
  >- (qexists_tac (Block n0 n l')
   \\ rw_ [v_all_vs_def])
  >- (qexists_tac (Block n0 n l')
   \\ rw_ [v_all_vs_def])
  >- (first_x_assum drule
   \\ rw_ []
   \\ metis_tac [])
  \\ metis_tac [])

/- HOL4: ∀x ts tag xs. MEM (Block ts tag xs) (v_all_vs [x]) ⇒ MEM ts (v_all_ts x) -/
theorem v_all_vs_ts (x : v) (ts : Nat) (tag : Nat) (xs : List v) :
    MEM (v.Block ts tag xs) (v_all_vs [x]) → MEM ts (v_all_ts x) := by replayed

/- HOL4: ∀l v. MEM v l ⇒ MEM v (v_all_vs l) -/
theorem MEM_v_all_vs (l : List v) (v : dataSem.v) : MEM v l → MEM v (v_all_vs l) := by
  hol4 ⟨l v⟩ (recInduct v_all_vs_ind
  \\ rw_ [v_all_vs_def]
  \\ metis_tac [])

/- HOL4: ∀v stack refs. MEM v stack ⇒ v ∈ all_vs refs stack -/
theorem MEM_stack_all_vs (v : dataSem.v) (stack : List dataSem.v) (refs : spt (ref dataSem.v)) :
    MEM v stack → IN v (all_vs refs stack) := by
  hol4 ⟨v stack refs⟩ (rw_ [all_vs_def, MEM_v_all_vs])

/- HOL4: ∀x y ts. MEM ts (v_all_ts x) ∧ MEM x (v_all_vs [y]) ⇒ MEM ts (v_all_ts y) -/
theorem v_all_vs_ts_MEM (x : v) (y : v) (ts : Nat) :
    MEM ts (v_all_ts x) ∧ MEM x (v_all_vs [y]) → MEM ts (v_all_ts y) := by replayed

/- HOL4: ∀x y z. MEM y (v_all_vs x) ∧ MEM z (v_all_vs [y]) ⇒ MEM z (v_all_vs x) -/
theorem v_all_vs_trans (x : List v) (y : v) (z : v) :
    MEM y (v_all_vs x) ∧ MEM z (v_all_vs [y]) → MEM z (v_all_vs x) := by
  hol4 ⟨x y z⟩ (rw_ []
  \\ Cases_on y
  \\ fs [v_all_vs_def]
  \\ rveq
  \\ fs [v_all_vs_def]
  \\ (drule v_all_vs_MEM \\ disch_then assume_tac)
  \\ fs [])

/- HOL4: ∀x ts stack refs. x ∈ all_vs refs stack ∧ MEM ts (v_all_ts x) ⇒ ts ∈ all_ts refs stack -/
theorem MEM_in_all_ts (x : v) (ts : Nat) (stack : List v) (refs : spt (ref v)) :
    IN x (all_vs refs stack) ∧ MEM ts (v_all_ts x) → IN ts (all_ts refs stack) := by replayed

/- HOL4: ∀x y refs stack. x ∈ all_vs refs stack ∧ MEM y (v_all_vs [x]) ⇒ y ∈ all_vs refs stack -/
theorem MEM_in_all_vs (x : v) (y : v) (refs : spt (ref v)) (stack : List v) :
    IN x (all_vs refs stack) ∧ MEM y (v_all_vs [x]) → IN y (all_vs refs stack) := by
  hol4 ⟨x y refs stack⟩ (rw_ [all_vs_def]
  \\ metis_tac [v_all_vs_trans])

/- HOL4: ∀x y ts. MEM x (v_all_vs y) ∧ MEM ts (v_all_ts x) ⇒ MEM ts (FLAT (MAP v_all_ts y)) -/
theorem v_all_vs_ts_list (x : v) (y : List v) (ts : Nat) :
    MEM x (v_all_vs y) ∧ MEM ts (v_all_ts x) → MEM ts (FLAT (MAP v_all_ts y)) := by replayed

/- HOL4: ∀ck v refs y f tf heap ts' a.
    v_inv conf v refs (y,f,tf,heap) ∧ ts' ∉ FDOM tf ⇒ v_inv_ck ck conf v refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update_thm_lemma {α : Type} [Nonempty α] (conf : config) (ck : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ts' : Nat) (a : Nat) :
    v_inv conf v refs (y, f, tf, heap) ∧ ¬IN ts' (FDOM tf) → v_inv_ck ck conf v refs (y, f, FUPDATE tf (ts', a), heap) := by replayed

/- HOL4: ∀conf v refs y f tf heap ts' a.
    v_inv conf v refs (y,f,tf,heap) ∧ ts' ∉ FDOM tf ⇒ v_inv conf v refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update_thm {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ts' : Nat) (a : Nat) :
    v_inv conf v refs (y, f, tf, heap) ∧ ¬IN ts' (FDOM tf) → v_inv conf v refs (y, f, FUPDATE tf (ts', a), heap) := by
  hol4 ⟨conf v refs y f tf heap ts' a⟩ (metis_tac [v_inv_eq, v_inv_tf_update_thm_lemma])

/- HOL4: ∀ck v refs y f tf heap ts' a.
    v_inv conf v refs (y,f,tf,heap) ∧ ts' ∉ all_ts refs stack ∧ ¬MEM ts' (v_all_ts v) ⇒
    v_inv_ck ck conf v refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update_thm_alt_lemma {α : Type} [Nonempty α] (conf : config) (stack : List v) (ck : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ts' : Nat) (a : Nat) :
    v_inv conf v refs (y, f, tf, heap) ∧ ¬IN ts' (all_ts refs stack) ∧ ¬MEM ts' (v_all_ts v) →
      v_inv_ck ck conf v refs (y, f, FUPDATE tf (ts', a), heap) := by replayed

/- HOL4: ∀conf v refs y f tf heap ts' a stack.
    v_inv conf v refs (y,f,tf,heap) ∧ ts' ∉ all_ts refs stack ∧ ¬MEM ts' (v_all_ts v) ⇒
    v_inv conf v refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update_thm_alt {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ts' : Nat) (a : Nat) (stack : List dataSem.v) :
    v_inv conf v refs (y, f, tf, heap) ∧ ¬IN ts' (all_ts refs stack) ∧ ¬MEM ts' (v_all_ts v) →
      v_inv conf v refs (y, f, FUPDATE tf (ts', a), heap) := by
  hol4 ⟨conf v refs y f tf heap ts' a stack⟩ (metis_tac [v_inv_eq, v_inv_tf_update_thm_alt_lemma])

/- HOL4: ∀ck v1 refs v2.
    v_inv conf v1 refs v2 ⇒
    ∀ts tag xs y f tf heap.
      v1 = Block ts tag xs ∧ v2 = (y,f,tf,heap) ∧ v1 ∈ all_vs refs stack ∧ ts' ∉ all_ts refs stack ⇒
      v_inv_ck ck conf v1 refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update_lemma {α : Type} [Nonempty α] (conf : config) (stack : List v) (ts' : Nat) (a : Nat) (ck : Nat) (v1 : v) (refs : spt (ref v)) (v2 : heap_address (word_loc α) × fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v1 refs v2 →
      ∀ (ts tag : Nat) (xs : List v) (y : heap_address (word_loc α)) (f tf : fmap Nat Nat)
        (heap : List (heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α)))),
        v1 = v.Block ts tag xs ∧ v2 = (y, f, tf, heap) ∧ IN v1 (all_vs refs stack) ∧ ¬IN ts' (all_ts refs stack) →
          v_inv_ck ck conf v1 refs (y, f, FUPDATE tf (ts', a), heap) := by
  hol4 ⟨ck v1 refs v2⟩ (rpt strip_tac
  \\ gvs []
  \\ irule v_inv_tf_update_thm_alt_lemma
  \\ metis_tac [MEM_in_all_ts])

/- HOL4: ∀conf refs y f tf heap heap1 a stack ts ts' tag xs.
    Block ts tag xs ∈ all_vs refs stack ∧ ts' ∉ all_ts refs stack ∧ v_inv conf (Block ts tag xs) refs (y,f,tf,heap) ⇒
    v_inv conf (Block ts tag xs) refs (y,f,tf⟨ts' ↦ a⟩,heap) -/
theorem v_inv_tf_update {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap1 : β) (a : Nat) (stack : List v) (ts : Nat) (ts' : Nat) (tag : Nat) (xs : List v) :
    IN (v.Block ts tag xs) (all_vs refs stack) ∧
        ¬IN ts' (all_ts refs stack) ∧ v_inv conf (v.Block ts tag xs) refs (y, f, tf, heap) →
      v_inv conf (v.Block ts tag xs) refs (y, f, FUPDATE tf (ts', a), heap) := by
  hol4 ⟨conf refs y f tf heap heap1 a stack ts ts' tag xs⟩ (metis_tac [v_inv_eq, v_inv_tf_update_lemma])

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ⇒
    (∀x. MEM x (v_all_ts v1) ⇒ x ∈ P) ∧ (∀x. x ∈ all_ts refs stack ⇒ x ∈ P) ⇒
    v_inv_ck ck conf v1 refs (y,f,DRESTRICT tf P,heap) -/
theorem v_inv_tf_restrict_lemma {α : Type} [Nonempty α] (conf : config) (P : Nat → Prop) (stack : List v) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) →
      ((∀ (x : Nat), MEM x (v_all_ts v1) → IN x P) ∧ ∀ (x : Nat), IN x (all_ts refs stack) → IN x P) →
        v_inv_ck ck conf v1 refs (y, f, DRESTRICT tf P, heap) := by replayed

/- HOL4: ∀conf v refs stack y f tf heap P.
    v_inv conf v refs (y,f,tf,heap) ∧ (∀x. MEM x (v_all_ts v) ⇒ x ∈ P) ∧ (∀x. x ∈ all_ts refs stack ⇒ x ∈ P) ⇒
    v_inv conf v refs (y,f,DRESTRICT tf P,heap) -/
theorem v_inv_tf_restrict {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (stack : List dataSem.v) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (P : Nat → Prop) :
    (v_inv conf v refs (y, f, tf, heap) ∧
        (∀ (x : Nat), MEM x (v_all_ts v) → IN x P) ∧ ∀ (x : Nat), IN x (all_ts refs stack) → IN x P) →
      v_inv conf v refs (y, f, DRESTRICT tf P, heap) := by replayed

/- HOL4: ∀x y. v_all_vs (x ++ y) = v_all_vs x ++ v_all_vs y -/
theorem v_all_vs_append (x : List v) (y : List v) : v_all_vs (APPEND x y) = APPEND (v_all_vs x) (v_all_vs y) := by
  hol4 ⟨x y⟩ (recInduct v_all_vs_ind
  \\ rw_ [v_all_vs_def])

/- HOL4: ∀x v xs. MEM x (v_all_vs (v::xs)) ⇒ MEM x (v_all_vs [v]) ∨ MEM x (v_all_vs xs) -/
theorem MEM_v_all_vs_split (x : v) (v : dataSem.v) (xs : List dataSem.v) :
    MEM x (v_all_vs (v :: xs)) → MEM x (v_all_vs [v]) ∨ MEM x (v_all_vs xs) := by
  hol4 ⟨x v xs⟩ (once_rewrite_tac [CONS_APPEND]
  \\ once_rewrite_tac [v_all_vs_append]
  \\ simp_ [v_all_vs_def])

/- HOL4: MEM x (v_all_vs (v::y::xs)) ⇒ MEM x (v_all_vs (v::xs)) ∨ MEM x (v_all_vs [y]) -/
theorem MEM_v_all_vs_split2 (x : v) (v : dataSem.v) (y : dataSem.v) (xs : List dataSem.v) :
    MEM x (v_all_vs (v :: y :: xs)) →
      MEM x (v_all_vs (v :: xs)) ∨ MEM x (v_all_vs [y]) := by replayed

/- HOL4: ∀x v xs. MEM x (v_all_vs [v]) ⇒ MEM x (v_all_vs (v::xs)) -/
theorem MEM_v_all_vs_extend_tl (x : v) (v : dataSem.v) (xs : List dataSem.v) :
    MEM x (v_all_vs [v]) → MEM x (v_all_vs (v :: xs)) := by replayed

/- HOL4: ∀x v xs. MEM x (v_all_vs xs) ⇒ MEM x (v_all_vs (v::xs)) -/
theorem MEM_v_all_vs_extend_hd (x : v) (v : dataSem.v) (xs : List dataSem.v) :
    MEM x (v_all_vs xs) → MEM x (v_all_vs (v :: xs)) := by replayed

/- HOL4: MEM x (v_all_vs xs) ⇒ MEM x (v_all_vs (xs ++ ys)) -/
theorem MEM_v_all_vs_extend_append (x : v) (xs : List v) (ys : List v) :
    MEM x (v_all_vs xs) → MEM x (v_all_vs (APPEND xs ys)) := by
  hol4 ⟨⟩ (simp_ [v_all_vs_append])

/- HOL4: ∀xs i x. i < LENGTH xs ∧ MEM x (v_all_vs [xs❲i❳]) ⇒ MEM x (v_all_vs xs) -/
theorem MEM_v_all_vs_EL (xs : List v) (i : Nat) (x : v) :
    i < LENGTH xs ∧ MEM x (v_all_vs [EL i xs]) → MEM x (v_all_vs xs) := by replayed

/- HOL4: ∀xs i v x. MEM x (v_all_vs xs❲i ↦ v❳) ⇒ MEM x (v_all_vs [v]) ∨ MEM x (v_all_vs xs) -/
theorem MEM_v_all_vs_LUPDATE (xs : List v) (i : Nat) (v : dataSem.v) (x : dataSem.v) :
    MEM x (v_all_vs (LUPDATE v i xs)) → MEM x (v_all_vs [v]) ∨ MEM x (v_all_vs xs) := by
  hol4 ⟨xs i v x⟩ (Induct
  \\ gvs [LUPDATE_DEF, v_all_vs_def]
  \\ rw_ []
  \\ with_thm MEM_v_all_vs_split dxrule
  \\ simp_ []
  \\ strip_tac
  \\ simp_ []
  >- (drule MEM_v_all_vs_extend_hd
   \\ simp_ [])
  >- (drule MEM_v_all_vs_extend_tl
   \\ simp_ [])
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs []
  \\ drule MEM_v_all_vs_extend_hd
  \\ simp_ [])

/- HOL4: all_vs refs (Block t tag xs::ys) = Block t tag xs INSERT all_vs refs (xs ++ ys) -/
theorem all_vs_Block (refs : spt (ref v)) (t : Nat) (tag : Nat) (xs : List v) (ys : List v) :
    all_vs refs (v.Block t tag xs :: ys) = INSERT (v.Block t tag xs) (all_vs refs (APPEND xs ys)) := by
  hol4 ⟨⟩ (fs [all_vs_def, v_all_vs_def, v_all_vs_append]
  \\ gvs [EXTENSION]
  \\ metis_tac [])

/- HOL4: blocks_unique ts s ⇒ blocks_unique (ts + 1) (Block ts tag xs INSERT s) -/
theorem blocks_unique_cons_thm (ts : Nat) (s : v → Prop) (tag : Nat) (xs : List v) :
    blocks_unique ts s → blocks_unique (ts + 1) (INSERT (v.Block ts tag xs) s) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ gvs []
  \\ metis_tac [DECIDE (n < m → n < m + (1 : Nat)), DECIDE (¬ (n < (n : Nat)))])

/- HOL4: abs_ml_inv conf (xs ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH xs < sp ∧ xs ≠ [] ⇒
  ∃rs roots2 heap2.
    roots = rs ++ roots2 ∧ LENGTH rs = LENGTH xs ∧
    heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2,T) ∧
    abs_ml_inv conf (Block ts tag xs::stack) refs
      (Pointer a (Word (ptr_bits conf tag (LENGTH xs)))::roots2,heap2,be,a + el_length (BlockRep tag rs),
       sp − el_length (BlockRep tag rs),sp1,gens) limit (ts + 1) -/
theorem cons_thm_alt {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : config) (xs : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (tag : Nat) :
    abs_ml_inv conf (APPEND xs stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ LENGTH xs < sp ∧ ¬xs = [] →
      ∃ rs roots2 heap2,
        roots = APPEND rs roots2 ∧
          LENGTH rs = LENGTH xs ∧
            heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2, True) ∧
              abs_ml_inv conf (v.Block ts tag xs :: stack) refs
                (heap_address.Pointer a (Word (ptr_bits conf tag (LENGTH xs))) :: roots2, heap2, be,
                  a + el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List β)),
                  sp - el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List γ)),
                  sp1, gens)
                limit (ts + (1 : Nat)) := by replayed

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ tag < dimword (:α) DIV 4 ∧ ¬is_exn_tag tag ⇒
  abs_ml_inv conf (Block 0 tag []::stack) refs (Data (Word (BlockNil tag))::roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem cons_thm_EMPTY {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (tag : Nat) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ tag < dimword α / 4 ∧ ¬is_exn_tag tag →
      abs_ml_inv conf (v.Block 0 tag [] :: stack) refs
        (heap_address.Data (Word (BlockNil tag)) :: roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ 0 < sp ∧ is_exn_tag tag ⇒
  ∃heap2.
    heap_store_unused_alt a (sp + sp1) (BlockRep tag []) heap = (heap2,T) ∧
    abs_ml_inv conf (Block 0 tag []::stack) refs
      (Pointer a (Word (ptr_bits conf tag 0))::roots,heap2,be,a + 1,sp − 1,sp1,gens) limit ts -/
theorem cons_thm_empty_exn {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (tag : Nat) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ 0 < sp ∧ is_exn_tag tag →
      ∃ heap2,
        heap_store_unused_alt a (sp + sp1) (BlockRep tag []) heap = (heap2, True) ∧
          abs_ml_inv conf (v.Block 0 tag [] :: stack) refs
            (heap_address.Pointer a (Word (ptr_bits conf tag 0)) :: roots, heap2, be, a + 1, sp - 1, sp1, gens) limit ts := by replayed

/- HOL4: abs_ml_inv conf full_stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ full_stack = xs ++ stack ∧ LENGTH xs < sp ∧ (xs ≠ [] ∨ is_exn_tag tag) ⇒
  ∃rs roots2 heap2.
    roots = rs ++ roots2 ∧ LENGTH rs = LENGTH xs ∧ heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2,T) ∧
    abs_ml_inv conf (Block (if xs = [] then 0 else ts) tag xs::stack) refs
      (Pointer a (Word (ptr_bits conf tag (LENGTH xs)))::roots2,heap2,be,a + el_length (BlockRep tag rs),sp − el_length (BlockRep tag rs),sp1,gens) limit
      (if xs = [] then ts else ts + 1) -/
theorem cons_thm_boxed {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : config) (full_stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs : List v) (stack : List v) (tag : Nat) :
    abs_ml_inv conf full_stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        full_stack = APPEND xs stack ∧ LENGTH xs < sp ∧ (¬xs = [] ∨ is_exn_tag tag) →
      ∃ rs roots2 heap2,
        roots = APPEND rs roots2 ∧
          LENGTH rs = LENGTH xs ∧
            heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2, True) ∧
              abs_ml_inv conf (v.Block (if xs = [] then 0 else ts) tag xs :: stack) refs
                (heap_address.Pointer a (Word (ptr_bits conf tag (LENGTH xs))) :: roots2, heap2, be,
                  a + el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List β)),
                  sp - el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List γ)),
                  sp1, gens)
                limit (if xs = [] then ts else ts + (1 : Nat)) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (ws ++ stack)) ⇒ blocks_unique ts (all_vs refs (Word64 w64::stack)) -/
theorem blocks_unique_Word64 (ts : Nat) (refs : spt (ref v)) (ws : List v) (stack : List v) (w64 : word (Fin 64)) :
    blocks_unique ts (all_vs refs (APPEND ws stack)) → blocks_unique ts (all_vs refs (v.Word64 w64 :: stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (ws ++ stack) refs (rs ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH ws = LENGTH rs ∧
  Word64Rep (:α) w64 = DataElement [] len (Word64Tag,xs) ∧ LENGTH xs < sp ⇒
  ∃heap2.
    heap_store_unused_alt a (sp + sp1) (Word64Rep (:α) w64) heap = (heap2,T) ∧
    abs_ml_inv conf (Word64 w64::stack) refs (Pointer a (Word 0w)::roots,heap2,be,a + len + 1,sp − len − 1,sp1,gens)
      limit ts -/
theorem word64_alt_thm {α : Type} [Nonempty α] (conf : config) (ws : List v) (stack : List v) (refs : spt (ref v)) (rs : List (heap_address (word_loc α))) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (w64 : word (Fin 64)) (len : Nat) (xs : List (word_loc α)) :
    abs_ml_inv conf (APPEND ws stack) refs (APPEND rs roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH ws = LENGTH rs ∧
          (Word64Rep α w64 : heap_element (word_loc α) (tag × List (word_loc α))) =
              heap_element.DataElement [] len (tag.Word64Tag, xs) ∧
            LENGTH xs < sp →
      ∃ heap2,
        heap_store_unused_alt a (sp + sp1) (Word64Rep α w64) heap = (heap2, True) ∧
          abs_ml_inv conf (v.Word64 w64 :: stack) refs
            (heap_address.Pointer a (Word (n2w 0)) :: roots, heap2, be, a + len + (1 : Nat), sp - len - (1 : Nat), sp1,
              gens)
            limit ts := by replayed

/- HOL4: blocks_unique ts (all_vs refs (ws ++ stack)) ⇒ blocks_unique ts (all_vs refs (Number i::stack)) -/
theorem blocks_unique_Number (ts : Nat) (refs : spt (ref v)) (ws : List v) (stack : List v) (i : Int) :
    blocks_unique ts (all_vs refs (APPEND ws stack)) → blocks_unique ts (all_vs refs (v.Number i :: stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (ws ++ stack) refs (rs ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH ws = LENGTH rs ∧
  ¬small_int (dimindex (:α)) i ∧ Bignum i = DataElement [] len (tag,xs) ∧ LENGTH xs < sp ⇒
  ∃heap2.
    heap_store_unused_alt a (sp + sp1) (Bignum i) heap = (heap2,T) ∧
    abs_ml_inv conf (Number i::stack) refs (Pointer a (Word 0w)::roots,heap2,be,a + len + 1,sp − len − 1,sp1,gens) limit
      ts -/
theorem bignum_alt_thm {α : Type} [Nonempty α] (conf : config) (ws : List v) (stack : List v) (refs : spt (ref v)) (rs : List (heap_address (word_loc α))) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (i : Int) (len : Nat) (tag : data_to_word_memoryProof.tag) (xs : List (word_loc α)) :
    abs_ml_inv conf (APPEND ws stack) refs (APPEND rs roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH ws = LENGTH rs ∧
          ¬small_int (dimindex α) i ∧
            (Bignum i : heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α))) =
                heap_element.DataElement [] len (tag, xs) ∧
              LENGTH xs < sp →
      ∃ heap2,
        heap_store_unused_alt a (sp + sp1) (Bignum i) heap = (heap2, True) ∧
          abs_ml_inv conf (v.Number i :: stack) refs
            (heap_address.Pointer a (Word (n2w 0)) :: roots, heap2, be, a + len + (1 : Nat), sp - len - (1 : Nat), sp1,
              gens)
            limit ts := by replayed

/- HOL4: ref_edge (insert ptr (ValueArray xs) refs) x y ⇔ if x = ptr then MEM y (get_refs (Block 0 ARB xs)) else ref_edge refs x y -/
theorem ref_edge_ValueArray (ptr : Nat) (xs : List v) (refs : spt (ref v)) (x : Nat) (y : Nat) :
    ref_edge (sptree.insert ptr (ValueArray xs) refs) x y =
      if x = ptr then MEM y (get_refs (v.Block 0 ARB xs)) else ref_edge refs x y := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM, ref_edge_def]
  \\ rpt strip_tac
  \\ fs [FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
  \\ Cases_on (x = ptr)
  \\ fs []
  \\ rw_ [lookup_insert])

/- HOL4: ref_edge (insert ptr (Thunk ev v) refs) x y ⇔ if x = ptr then MEM y (get_refs (Block 0 ARB [v])) else ref_edge refs x y -/
theorem ref_edge_Thunk (ptr : Nat) (ev : thunk_mode) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : Nat) (y : Nat) :
    ref_edge (sptree.insert ptr (bvlSem.Thunk ev v) refs) x y =
      if x = ptr then MEM y (get_refs (dataSem.v.Block 0 ARB [v])) else ref_edge refs x y := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM, ref_edge_def]
  \\ rpt strip_tac
  \\ fs [FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
  \\ Cases_on (x = ptr)
  \\ fs []
  \\ rw_ [lookup_insert])

/- HOL4: reachable_refs (xs ++ RefPtr b ptr::stack) (insert ptr (ValueArray xs) refs) n ⇒ reachable_refs (xs ++ RefPtr b ptr::stack) refs n -/
theorem reachable_refs_UPDATE (xs : List v) (b : Prop) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (n : Nat) :
    reachable_refs (APPEND xs (v.RefPtr b ptr :: stack)) (sptree.insert ptr (ValueArray xs) refs) n →
      reachable_refs (APPEND xs (v.RefPtr b ptr :: stack)) refs n := by replayed

/- HOL4: reachable_refs (v::RefPtr b ptr::stack) (insert ptr (Thunk ev v) refs) n ⇒ reachable_refs (v::RefPtr b ptr::stack) refs n -/
theorem reachable_refs_Thunk_UPDATE (v : dataSem.v) (b : Prop) (ptr : Nat) (stack : List dataSem.v) (ev : thunk_mode) (refs : spt (ref dataSem.v)) (n : Nat) :
    reachable_refs (v :: dataSem.v.RefPtr b ptr :: stack) (sptree.insert ptr (bvlSem.Thunk ev v) refs) n →
      reachable_refs (v :: dataSem.v.RefPtr b ptr :: stack) refs n := by replayed

/- HOL4: reachable_refs (xs ++ RefPtr b ptr::stack) (insert ptr (ValueArray xs1) refs) n ⇒
  (∀v. MEM v xs1 ⇒ ¬MEM v xs ⇒ ∃xs2. lookup ptr refs = SOME (ValueArray xs2) ∧ MEM v xs2) ⇒
  reachable_refs (xs ++ RefPtr b ptr::stack) refs n -/
theorem reachable_refs_UPDATE1 (xs : List v) (b : Prop) (ptr : Nat) (stack : List v) (xs1 : List v) (refs : spt (ref v)) (n : Nat) :
    reachable_refs (APPEND xs (v.RefPtr b ptr :: stack)) (sptree.insert ptr (ValueArray xs1) refs) n →
      (∀ (v : v),
          MEM v xs1 →
            ¬MEM v xs → ∃ xs2, lookup ptr refs = some (ValueArray xs2) ∧ MEM v xs2) →
        reachable_refs (APPEND xs (v.RefPtr b ptr :: stack)) refs n := by replayed

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ∧ (ptr ∈ domain refs ⇒ ∃a b. lookup ptr refs = SOME (ByteArray a b)) ⇒
    v_inv_ck ck conf v1 (insert ptr (ByteArray fl xs) refs) (y,f,tf,heap) -/
theorem v_inv_ByteArray_insert_lemma {α : Type} [Nonempty α] (conf : config) (ptr : Nat) (fl : Prop) (xs : List (word (Fin 8))) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) ∧ (IN ptr (domain refs) → ∃ a b, lookup ptr refs = some (bvlSem.ByteArray a b)) →
      v_inv_ck ck conf v1 (sptree.insert ptr (bvlSem.ByteArray fl xs) refs) (y, f, tf, heap) := by replayed

/- HOL4: ∀conf v1 refs v2 f tf heap ptr fl xs.
    v_inv conf v1 refs (v2,f,tf,heap) ∧ (ptr ∈ domain refs ⇒ ∃a b. lookup ptr refs = SOME (ByteArray a b)) ⇒
    v_inv conf v1 (insert ptr (ByteArray fl xs) refs) (v2,f,tf,heap) -/
theorem v_inv_ByteArray_insert {α : Type} [Nonempty α] (conf : config) (v1 : v) (refs : spt (ref v)) (v2 : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (fl : Prop) (xs : List (word (Fin 8))) :
    v_inv conf v1 refs (v2, f, tf, heap) ∧ (IN ptr (domain refs) → ∃ a b, lookup ptr refs = some (bvlSem.ByteArray a b)) →
      v_inv conf v1 (sptree.insert ptr (bvlSem.ByteArray fl xs) refs) (v2, f, tf, heap) := by
  hol4 ⟨conf v1 refs v2 f tf heap ptr fl xs⟩ (metis_tac [v_inv_eq, v_inv_ByteArray_insert_lemma])

/- HOL4: ∀ha. LENGTH x = LENGTH y ⇒ heap_store (heap_length ha) [RefBlock x] (ha ++ RefBlock y::hb) = (ha ++ RefBlock x::hb,T) -/
theorem heap_store_RefBlock_thm {α β : Type} [Nonempty α] [Nonempty β] (x : List (heap_address α)) (y : List (heap_address α)) (hb : List (heap_element α (tag × List β))) (ha : List (heap_element α (tag × List β))) :
    LENGTH x = LENGTH y →
      heap_store (heap_length ha) [RefBlock x] (APPEND ha (RefBlock y :: hb)) = (APPEND ha (RefBlock x :: hb), True) := by
  hol4 ⟨ha⟩ (Induct
  \\ fs [heap_store_def, heap_length_def]
  >- fs [RefBlock_def, el_length_def]
  \\ strip_tac
  \\ rpt strip_tac
  \\ fs []
  \\ hol_have (¬(el_length h + SUM (MAP el_length ha) < el_length h) ∧ el_length h ≠ 0) by_ (Cases_on h
   \\ fs [el_length_def]
   \\ decide_tac)
  \\ fs [LET_DEF])

/- HOL4: heap_lookup n (ha ++ RefBlock y::hb) = SOME x ⇔
  if n < heap_length ha then heap_lookup n ha = SOME x
  else if n = heap_length ha then x = RefBlock y
  else if heap_length ha + (LENGTH y + 1) ≤ n then heap_lookup (n − heap_length ha − (LENGTH y + 1)) hb = SOME x
  else F -/
theorem heap_lookup_RefBlock_lemma {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (ha : List (heap_element α (tag × List β))) (y : List (heap_address α)) (hb : List (heap_element α (tag × List β))) (x : heap_element α (tag × List β)) :
    (heap_lookup n (APPEND ha (RefBlock y :: hb)) = some x) =
      if n < heap_length ha then heap_lookup n ha = some x
      else
        if n = heap_length ha then x = RefBlock y
        else
          if heap_length ha + (LENGTH y + 1) ≤ n then heap_lookup (n - heap_length ha - (LENGTH y + 1)) hb = some x
          else False := by replayed

/- HOL4: LENGTH y = LENGTH h ∧ heap_lookup n heap = SOME (RefBlock y) ⇒
  ∃heap2.
    heap_store n [RefBlock h] heap = (heap2,T) ∧ RefBlock_inv heap heap2 ∧ heap_lookup n heap2 = SOME (RefBlock h) ∧ heap_length heap2 = heap_length heap ∧
    FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
    (∀xs l d. MEM (DataElement xs l d) heap2 ⇒ DataElement xs l d = RefBlock h ∨ MEM (DataElement xs l d) heap) ∧
    (∀a. isSomeDataElement (heap_lookup a heap2) ⇔ isSomeDataElement (heap_lookup a heap)) ∧
    ∀m x. m ≠ n ∧ heap_lookup m heap = SOME x ⇒ heap_lookup m heap2 = SOME x -/
theorem heap_store_RefBlock {β α : Type} [Nonempty β] [Nonempty α] (y : List (heap_address α)) (h : List (heap_address α)) (n : Nat) (heap : List (heap_element α (tag × List β))) :
    LENGTH y = LENGTH h ∧ heap_lookup n heap = some (RefBlock y) →
      ∃ heap2,
        heap_store n [RefBlock h] heap = (heap2, True) ∧
          RefBlock_inv heap heap2 ∧
            heap_lookup n heap2 = some (RefBlock h) ∧
              heap_length heap2 = heap_length heap ∧
                FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
                  (∀ (xs : List (heap_address α)) (l : Nat) (d : tag × List β),
                      MEM (heap_element.DataElement xs l d) heap2 →
                        heap_element.DataElement xs l d = RefBlock h ∨
                          MEM (heap_element.DataElement xs l d) heap) ∧
                    (∀ (a : Nat), isSomeDataElement (heap_lookup a heap2) = isSomeDataElement (heap_lookup a heap)) ∧
                      ∀ (m : Nat) (x : heap_element α (tag × List β)),
                        ¬m = n ∧ heap_lookup m heap = some x → heap_lookup m heap2 = some x := by replayed

/- HOL4: ¬isRefBlock (Bignum x) ∧ ¬isRefBlock (Word64Rep a w) ∧ ¬isRefBlock (DataElement xs (LENGTH xs) (BlockTag n,[])) -/
theorem NOT_isRefBlock {φ ε δ γ β α : Type} [Nonempty φ] [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (x : Int) (a : itself δ) (w : word (Fin 64)) (xs : List (heap_address ε)) (n : Nat) :
    ¬isRefBlock (Bignum x : heap_element α (tag × List (word_loc β))) ∧
      ¬isRefBlock (Word64Rep δ w : heap_element γ (tag × List (word_loc δ))) ∧
        ¬isRefBlock (heap_element.DataElement xs (LENGTH xs) (tag.BlockTag n, []) : heap_element ε (tag × List φ)) := by
  unfold Word64Rep
  split <;> simp [isRefBlock, Bignum, RefBlock]

/- HOL4: ∀ck w refs x f tf heap.
    v_inv conf w refs (x,f,tf,heap) ∧ RefBlock_inv heap heap2 ⇒ (v_inv_ck ck conf w refs (x,f,tf,heap) ⇔ v_inv_ck ck conf w refs (x,f,tf,heap2)) -/
theorem v_inv_Ref_lemma {α : Type} [Nonempty α] (conf : config) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ck : Nat) (w : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf w refs (x, f, tf, heap) ∧ RefBlock_inv heap heap2 →
      v_inv_ck ck conf w refs (x, f, tf, heap) = v_inv_ck ck conf w refs (x, f, tf, heap2) := by replayed

/- HOL4: RefBlock_inv heap heap2 ⇒ ∀x h f tf. v_inv conf x refs (h,f,tf,heap2) ⇔ v_inv conf x refs (h,f,tf,heap) -/
theorem v_inv_Ref {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (conf : config) (refs : spt (ref v)) :
    RefBlock_inv heap heap2 →
      ∀ (x : v) (h : heap_address (word_loc α)) (f tf : fmap Nat Nat),
        v_inv conf x refs (h, f, tf, heap2) = v_inv conf x refs (h, f, tf, heap) := by
  hol4 ⟨⟩ (rw_ []
  \\ Cases_on (v_inv conf x refs (h,f,tf,heap))
  \\ gvs []
  >- (drule v_inv_Ref_lemma
   \\ gvs [v_inv_eq])
  \\ strip_tac
  \\ drule v_inv_Ref_lemma
  \\ gvs []
  \\ qexists_tac (heap)
  \\ gvs [RefBlock_inv_def, v_inv_eq]
  \\ metis_tac [])

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ∧ RefBlock_inv heap heap2 ∧
    (ptr ∈ domain refs ⇒ ∃as. lookup ptr refs = SOME (ValueArray as)) ⇒
    v_inv_ck ck conf v1 (insert ptr (ValueArray xs) refs) (y,f,tf,heap) -/
theorem v_inv_ValueArray_insert_lemma {α : Type} [Nonempty α] (conf : config) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (xs : List v) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) ∧
        RefBlock_inv heap heap2 ∧ (IN ptr (domain refs) → ∃ as, lookup ptr refs = some (ValueArray as)) →
      v_inv_ck ck conf v1 (sptree.insert ptr (ValueArray xs) refs) (y, f, tf, heap) := by replayed

/- HOL4: ∀conf v1 refs v2 f tf heap ptr xs heap2.
    RefBlock_inv heap heap2 ∧ v_inv conf v1 refs (v2,f,tf,heap) ∧
    (ptr ∈ domain refs ⇒ ∃as. lookup ptr refs = SOME (ValueArray as)) ⇒
    v_inv conf v1 (insert ptr (ValueArray xs) refs) (v2,f,tf,heap2) -/
theorem v_inv_ValueArray_insert {α : Type} [Nonempty α] (conf : config) (v1 : v) (refs : spt (ref v)) (v2 : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (xs : List v) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    RefBlock_inv heap heap2 ∧
        v_inv conf v1 refs (v2, f, tf, heap) ∧ (IN ptr (domain refs) → ∃ as, lookup ptr refs = some (ValueArray as)) →
      v_inv conf v1 (sptree.insert ptr (ValueArray xs) refs) (v2, f, tf, heap2) := by
  hol4 ⟨conf v1 refs v2 f tf heap ptr xs heap2⟩ (metis_tac [v_inv_eq, v_inv_ValueArray_insert_lemma, v_inv_Ref])

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ∧ ptr ∉ domain refs ∧ FDOM f ⊆ domain refs ⇒
    v_inv_ck ck conf v1 (insert ptr (MutBlock tag fin l cv r) refs) (y,f,tf,heap) -/
theorem v_inv_MutBlock_insert_lemma {α : Type} [Nonempty α] (conf : config) (ptr : Nat) (tag : Nat) (fin : Prop) (l : List v) (cv : v) (r : List v) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) ∧ ¬IN ptr (domain refs) ∧ SUBSET (FDOM f) (domain refs) →
      v_inv_ck ck conf v1 (sptree.insert ptr (MutBlock tag fin l cv r) refs) (y, f, tf, heap) := by replayed

/- HOL4: ∀conf v1 refs v2 f tf heap ptr tag fin l cv r.
    v_inv conf v1 refs (v2,f,tf,heap) ∧ ptr ∉ domain refs ∧ FDOM f ⊆ domain refs ⇒
    v_inv conf v1 (insert ptr (MutBlock tag fin l cv r) refs) (v2,f,tf,heap) -/
theorem v_inv_MutBlock_insert {α : Type} [Nonempty α] (conf : config) (v1 : v) (refs : spt (ref v)) (v2 : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (tag : Nat) (fin : Prop) (l : List v) (cv : v) (r : List v) :
    v_inv conf v1 refs (v2, f, tf, heap) ∧ ¬IN ptr (domain refs) ∧ SUBSET (FDOM f) (domain refs) →
      v_inv conf v1 (sptree.insert ptr (MutBlock tag fin l cv r) refs) (v2, f, tf, heap) := by
  hol4 ⟨conf v1 refs v2 f tf heap ptr tag fin l cv r⟩ (metis_tac [v_inv_eq, v_inv_MutBlock_insert_lemma])

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ∧ lookup ptr refs = SOME (MutBlock tag fin1 ll cv rr) ⇒
    v_inv_ck ck conf v1 (insert ptr (MutBlock tag fin2 ll cv rr) refs) (y,f,tf,heap) -/
theorem v_inv_MutBlock_fin_lemma {α : Type} [Nonempty α] (conf : config) (ptr : Nat) (tag : Nat) (fin1 : Prop) (ll : List v) (cv : v) (rr : List v) (fin2 : Prop) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) ∧ lookup ptr refs = some (MutBlock tag fin1 ll cv rr) →
      v_inv_ck ck conf v1 (sptree.insert ptr (MutBlock tag fin2 ll cv rr) refs) (y, f, tf, heap) := by replayed

/- HOL4: ∀cnf vv rfs yy ff tff hp pp tg b1 b2 l1 c1 r1.
    v_inv cnf vv rfs (yy,ff,tff,hp) ∧ lookup pp rfs = SOME (MutBlock tg b1 l1 c1 r1) ⇒
    v_inv cnf vv (insert pp (MutBlock tg b2 l1 c1 r1) rfs) (yy,ff,tff,hp) -/
theorem v_inv_MutBlock_fin {α : Type} [Nonempty α] (cnf : config) (vv : v) (rfs : spt (ref v)) (yy : heap_address (word_loc α)) (ff : fmap Nat Nat) (tff : fmap Nat Nat) (hp : List (heap_element (word_loc α) (tag × List (word_loc α)))) (pp : Nat) (tg : Nat) (b1 : Prop) (b2 : Prop) (l1 : List v) (c1 : v) (r1 : List v) :
    v_inv cnf vv rfs (yy, ff, tff, hp) ∧ lookup pp rfs = some (MutBlock tg b1 l1 c1 r1) →
      v_inv cnf vv (sptree.insert pp (MutBlock tg b2 l1 c1 r1) rfs) (yy, ff, tff, hp) := by
  hol4 ⟨cnf vv rfs yy ff tff hp pp tg b1 b2 l1 c1 r1⟩ (metis_tac [v_inv_eq, v_inv_MutBlock_fin_lemma])

/- HOL4: (∀x. (∃n r'. lookup n refs1 = SOME r' ∧ find_ref r' x) ∨ MEM x stack1 ⇒ (∃n r'. lookup n refs2 = SOME r' ∧ find_ref r' x) ∨ MEM x stack2) ⇒
  all_ts refs1 stack1 ⊆ all_ts refs2 stack2 -/
theorem all_ts_SUBSET_gen (refs1 : spt (ref v)) (stack1 : List v) (refs2 : spt (ref v)) (stack2 : List v) :
    (∀ (x : v),
        (∃ n r', lookup n refs1 = some r' ∧ find_ref r' x) ∨ MEM x stack1 →
          (∃ n r', lookup n refs2 = some r' ∧ find_ref r' x) ∨ MEM x stack2) →
      SUBSET (all_ts refs1 stack1) (all_ts refs2 stack2) := by replayed

/- HOL4: (∀x t.
     ((∃n r'. lookup n refs1 = SOME r' ∧ find_ref r' x) ∨ MEM x stack1) ∧ MEM t (v_all_ts x) ⇒
     ∃x'. ((∃n r'. lookup n refs2 = SOME r' ∧ find_ref r' x') ∨ MEM x' stack2) ∧ MEM t (v_all_ts x')) ⇒
  all_ts refs1 stack1 ⊆ all_ts refs2 stack2 -/
theorem all_ts_SUBSET_ts (refs1 : spt (ref v)) (stack1 : List v) (refs2 : spt (ref v)) (stack2 : List v) :
    (∀ (x : v) (t : Nat),
        ((∃ n r', lookup n refs1 = some r' ∧ find_ref r' x) ∨ MEM x stack1) ∧
            MEM t (v_all_ts x) →
          ∃ x',
            ((∃ n r', lookup n refs2 = some r' ∧ find_ref r' x') ∨ MEM x' stack2) ∧
              MEM t (v_all_ts x')) →
      SUBSET (all_ts refs1 stack1) (all_ts refs2 stack2) := by replayed

/- HOL4: ptr ∉ domain refs ⇒ all_ts refs (l ++ [c] ++ r ++ stack) ⊆ all_ts (insert ptr (MutBlock tag F l c r) refs) (RefPtr F ptr::stack) -/
theorem all_ts_mutcons (ptr : Nat) (refs : spt (ref v)) (l : List v) (c : v) (r : List v) (stack : List v) (tag : Nat) :
    ¬IN ptr (domain refs) →
      SUBSET (all_ts refs (APPEND (APPEND (APPEND l [c]) r) stack))
        (all_ts (sptree.insert ptr (MutBlock tag False l c r) refs) (v.RefPtr False ptr :: stack)) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (l ++ [c] ++ r ++ stack)) ⇒ blocks_unique ts (all_vs (insert ptr (MutBlock tag F l c r) refs) (RefPtr F ptr::stack)) -/
theorem blocks_unique_mutcons (ts : Nat) (refs : spt (ref v)) (l : List v) (c : v) (r : List v) (stack : List v) (ptr : Nat) (tag : Nat) :
    blocks_unique ts (all_vs refs (APPEND (APPEND (APPEND l [c]) r) stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (MutBlock tag False l c r) refs) (v.RefPtr False ptr :: stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ref_edge (insert ptr (MutBlock tag fin l c r) refs) x y ⇔ if x = ptr then MEM y (get_refs (Block 0 ARB (l ++ [c] ++ r))) else ref_edge refs x y -/
theorem ref_edge_MutBlock (ptr : Nat) (tag : Nat) (fin : Prop) (l : List v) (c : v) (r : List v) (refs : spt (ref v)) (x : Nat) (y : Nat) :
    ref_edge (sptree.insert ptr (MutBlock tag fin l c r) refs) x y =
      if x = ptr then MEM y (get_refs (v.Block 0 ARB (APPEND (APPEND l [c]) r))) else ref_edge refs x y := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM, ref_edge_def]
  \\ rpt strip_tac
  \\ fs [FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
  \\ Cases_on (x = ptr)
  \\ fs []
  \\ rw_ [lookup_insert])

/- HOL4: ∀r1 n.
    (ref_edge (insert ptr (MutBlock tag F l c r) refs))꙳ r1 n ⇒
    n ≠ ptr ⇒
    (ref_edge refs)꙳ r1 n ∨ ∃s. MEM s (get_refs (Block 0 ARB (l ++ [c] ++ r))) ∧ (ref_edge refs)꙳ s n -/
theorem reachable_refs_MutCons_lemma (ptr : Nat) (tag : Nat) (l : List v) (c : v) (r : List v) (refs : spt (ref v)) (r1 : Nat) (n : Nat) :
    RTC (ref_edge (sptree.insert ptr (MutBlock tag False l c r) refs)) r1 n →
      ¬n = ptr →
        RTC (ref_edge refs) r1 n ∨
          ∃ s, MEM s (get_refs (v.Block 0 ARB (APPEND (APPEND l [c]) r))) ∧ RTC (ref_edge refs) s n := by replayed

/- HOL4: reachable_refs (RefPtr F ptr::stack) (insert ptr (MutBlock tag F l c r) refs) n ∧ n ≠ ptr ∧ ptr ∉ domain refs ⇒ reachable_refs (l ++ [c] ++ r ++ stack) refs n -/
theorem reachable_refs_MutCons (ptr : Nat) (stack : List v) (tag : Nat) (l : List v) (c : v) (r : List v) (refs : spt (ref v)) (n : Nat) :
    reachable_refs (v.RefPtr False ptr :: stack) (sptree.insert ptr (MutBlock tag False l c r) refs) n ∧
        ¬n = ptr ∧ ¬IN ptr (domain refs) →
      reachable_refs (APPEND (APPEND (APPEND l [c]) r) stack) refs n := by replayed

/- HOL4: v_inv conf v refs (y,f,tf,heap) ∧ ptr ∉ domain refs ∧ FDOM f ⊆ domain refs ∧ heap_store_rel heap heap2 ⇒
  v_inv conf v (insert ptr (MutBlock tag F l c r) refs) (y,f⟨ptr ↦ a⟩,tf,heap2) -/
theorem v_inv_MutCons_step {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (tag : Nat) (l : List dataSem.v) (c : dataSem.v) (r : List dataSem.v) (a : Nat) :
    v_inv conf v refs (y, f, tf, heap) ∧
        ¬IN ptr (domain refs) ∧ SUBSET (FDOM f) (domain refs) ∧ heap_store_rel heap heap2 →
      v_inv conf v (sptree.insert ptr (MutBlock tag False l c r) refs) (y, FUPDATE f (ptr, a), tf, heap2) := by replayed

/- HOL4: ∀index vals. index < LENGTH vals ⇒ TAKE index vals ++ [vals❲index❳] ++ DROP (index + 1) vals = vals -/
theorem take_el_drop {α : Type} [Nonempty α] (index : Nat) (vals : List α) :
    index < LENGTH vals → APPEND (APPEND (TAKE index vals) [EL index vals]) (DROP (index + 1) vals) = vals := by replayed

/- HOL4: ptr ∉ domain refs ∧ dest_thunk v refs = NotThunk ⇒ dest_thunk v (insert ptr x refs) = NotThunk -/
theorem dest_thunk_insert_fresh (ptr : Nat) (refs : spt (ref v)) (v : dataSem.v) (x : ref dataSem.v) :
    ¬IN ptr (domain refs) ∧ dest_thunk v refs = dest_thunk_ret.NotThunk →
      dest_thunk v (sptree.insert ptr x refs) = dest_thunk_ret.NotThunk := by
  hol4 ⟨⟩ (rw_ [oneline dest_thunk_def]
  \\ every_case_tac
  \\ gvs [lookup_insert, AllCaseEqs, domain_lookup])

/- HOL4: abs_ml_inv conf (l ++ [c] ++ r ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH (l ++ [c] ++ r) < sp ∧ ptr ∉ domain refs ∧
  (∀gs. conf.gc_kind ≠ Generational gs) ⇒
  ∃rs roots2 heap2.
    roots = rs ++ roots2 ∧ LENGTH rs = LENGTH (l ++ [c] ++ r) ∧ heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2,T) ∧
    abs_ml_inv conf (RefPtr F ptr::stack) (insert ptr (MutBlock tag F l c r) refs)
      (Pointer a (Word (ptr_bits conf tag (LENGTH (l ++ [c] ++ r))))::roots2,heap2,be,a + el_length (BlockRep tag rs),sp − el_length (BlockRep tag rs),sp1,gens)
      limit ts -/
theorem mutcons_thm_alt {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : config) (l : List v) (c : v) (r : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (ptr : Nat) (tag : Nat) :
    (abs_ml_inv conf (APPEND (APPEND (APPEND l [c]) r) stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH (APPEND (APPEND l [c]) r) < sp ∧
          ¬IN ptr (domain refs) ∧
            ∀ (gs : List Nat), ¬data_to_word.recordtype.config.seldef.gc_kind conf = Generational gs) →
      ∃ rs roots2 heap2,
        roots = APPEND rs roots2 ∧
          LENGTH rs = LENGTH (APPEND (APPEND l [c]) r) ∧
            heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2, True) ∧
              abs_ml_inv conf (v.RefPtr False ptr :: stack) (sptree.insert ptr (MutBlock tag False l c r) refs)
                (heap_address.Pointer a (Word (ptr_bits conf tag (LENGTH (APPEND (APPEND l [c]) r)))) :: roots2, heap2,
                  be, a + el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List β)),
                  sp - el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List γ)),
                  sp1, gens)
                limit ts := by replayed

/- HOL4: abs_ml_inv conf (xs ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH xs < sp ∧ index < LENGTH xs ∧ ptr ∉ domain refs ∧
  (∀gs. conf.gc_kind ≠ Generational gs) ⇒
  ∃rs roots2 heap2.
    roots = rs ++ roots2 ∧ LENGTH rs = LENGTH xs ∧ heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2,T) ∧
    abs_ml_inv conf (RefPtr F ptr::stack) (insert ptr (MutBlock tag F (TAKE index xs) xs❲index❳ (DROP (index + 1) xs)) refs)
      (Pointer a (Word (ptr_bits conf tag (LENGTH xs)))::roots2,heap2,be,a + el_length (BlockRep tag rs),sp − el_length (BlockRep tag rs),sp1,gens) limit ts -/
theorem mutcons_thm {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : config) (xs : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (index : Nat) (ptr : Nat) (tag : Nat) :
    (abs_ml_inv conf (APPEND xs stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH xs < sp ∧
          index < LENGTH xs ∧
            ¬IN ptr (domain refs) ∧
              ∀ (gs : List Nat), ¬data_to_word.recordtype.config.seldef.gc_kind conf = Generational gs) →
      ∃ rs roots2 heap2,
        roots = APPEND rs roots2 ∧
          LENGTH rs = LENGTH xs ∧
            heap_store_unused_alt a (sp + sp1) (BlockRep tag rs) heap = (heap2, True) ∧
              abs_ml_inv conf (v.RefPtr False ptr :: stack)
                (sptree.insert ptr (MutBlock tag False (TAKE index xs) (EL index xs) (DROP (index + (1 : Nat)) xs)) refs)
                (heap_address.Pointer a (Word (ptr_bits conf tag (LENGTH xs))) :: roots2, heap2, be,
                  a + el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List β)),
                  sp - el_length (BlockRep tag rs : heap_element (word_loc α) (data_to_word_memoryProof.tag × List γ)),
                  sp1, gens)
                limit ts := by replayed

/- HOL4: ∀ha. heap_store (heap_length ha) [ThunkBlock ev1 v1] (ha ++ ThunkBlock ev2 v2::hb) = (ha ++ ThunkBlock ev1 v1::hb,T) -/
theorem heap_store_ThunkBlock_thm {α β : Type} [Nonempty α] [Nonempty β] (ev1 : thunk_mode) (v1 : heap_address α) (ev2 : thunk_mode) (v2 : heap_address α) (hb : List (heap_element α (tag × List β))) (ha : List (heap_element α (tag × List β))) :
    heap_store (heap_length ha) [ThunkBlock ev1 v1] (APPEND ha (ThunkBlock ev2 v2 :: hb)) =
      (APPEND ha (ThunkBlock ev1 v1 :: hb), True) := by
  hol4 ⟨ha⟩ (Induct
  \\ fs [heap_store_def, heap_length_def]
  >- (fs [ThunkBlock_def, el_length_def]
   \\ strip_tac)
  \\ rpt strip_tac
  \\ fs []
  \\ hol_have (¬(el_length h + SUM (MAP el_length ha) < el_length h) ∧ el_length h ≠ 0) by_ (Cases_on h
   \\ fs [el_length_def]
   \\ decide_tac)
  \\ fs [LET_DEF])

/- HOL4: heap_lookup n (ha ++ ThunkBlock ev v::hb) = SOME x ⇔
  if n < heap_length ha then heap_lookup n ha = SOME x
  else if n = heap_length ha then x = ThunkBlock ev v
  else if heap_length ha + 2 ≤ n then heap_lookup (n − heap_length ha − 2) hb = SOME x
  else F -/
theorem heap_lookup_ThunkBlock_lemma {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (ha : List (heap_element α (tag × List β))) (ev : thunk_mode) (v : heap_address α) (hb : List (heap_element α (tag × List β))) (x : heap_element α (tag × List β)) :
    (heap_lookup n (APPEND ha (ThunkBlock ev v :: hb)) = some x) =
      if n < heap_length ha then heap_lookup n ha = some x
      else
        if n = heap_length ha then x = ThunkBlock ev v
        else if heap_length ha + 2 ≤ n then heap_lookup (n - heap_length ha - 2) hb = some x else False := by replayed

/- HOL4: heap_lookup n heap = SOME (ThunkBlock NotEvaluated y) ⇒
  ∃heap2.
    heap_store n [ThunkBlock ev h] heap = (heap2,T) ∧ heap_lookup n heap2 = SOME (ThunkBlock ev h) ∧ heap_length heap2 = heap_length heap ∧
    FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
    (∀xs l d. MEM (DataElement xs l d) heap2 ⇒ DataElement xs l d = ThunkBlock ev h ∨ MEM (DataElement xs l d) heap) ∧
    (∀a. isSomeDataElement (heap_lookup a heap2) ⇔ isSomeDataElement (heap_lookup a heap)) ∧
    ∀m x. m ≠ n ∧ heap_lookup m heap = SOME x ⇒ heap_lookup m heap2 = SOME x -/
theorem heap_store_ThunkBlock {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (heap : List (heap_element α (tag × List β))) (y : heap_address α) (ev : thunk_mode) (h : heap_address α) :
    heap_lookup n heap = some (ThunkBlock NotEvaluated y) →
      ∃ heap2,
        heap_store n [ThunkBlock ev h] heap = (heap2, True) ∧
          heap_lookup n heap2 = some (ThunkBlock ev h) ∧
            heap_length heap2 = heap_length heap ∧
              FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
                (∀ (xs : List (heap_address α)) (l : Nat) (d : tag × List β),
                    MEM (heap_element.DataElement xs l d) heap2 →
                      heap_element.DataElement xs l d = ThunkBlock ev h ∨
                        MEM (heap_element.DataElement xs l d) heap) ∧
                  (∀ (a : Nat), isSomeDataElement (heap_lookup a heap2) = isSomeDataElement (heap_lookup a heap)) ∧
                    ∀ (m : Nat) (x : heap_element α (tag × List β)),
                      ¬m = n ∧ heap_lookup m heap = some x → heap_lookup m heap2 = some x := by replayed

/- HOL4: INJ (FAPPLY f) (FDOM f) {a | isSomeDataElement (heap_lookup a heap)} ∧ n ∈ FDOM f ∧ ptr ∈ FDOM f ∧ n ≠ ptr ⇒
  f⟨n⟩ ≠ f⟨ptr⟩ -/
theorem INJ_NEQ {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f : fmap α Nat) (heap : List (heap_element β γ)) (n : α) (ptr : α) :
    INJ (FAPPLY f) (FDOM f) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap))) ∧
        IN n (FDOM f) ∧ IN ptr (FDOM f) ∧ ¬n = ptr →
      ¬FAPPLY f n = FAPPLY f ptr := by replayed

/- HOL4: ∀ck v1 refs x f tf heap ptr v y q.
    v_inv conf v1 refs (x,f,tf,heap) ∧ INJ (FAPPLY f) (FDOM f) {a | isSomeDataElement (heap_lookup a heap)} ∧ ptr ∈ FDOM f ∧
    lookup ptr refs = SOME (Thunk NotEvaluated v) ∧ heap_lookup f⟨ptr⟩ heap = SOME (ThunkBlock NotEvaluated y) ∧ v_inv conf v refs (y,f,tf,heap) ∧
    (ev = Evaluated ⇒ dest_thunk h refs = NotThunk) ∧ heap_store f⟨ptr⟩ [ThunkBlock ev q] heap = (heap2,T) ∧ heap_lookup f⟨ptr⟩ heap2 = SOME (ThunkBlock ev q) ∧
    (∀m x. m ≠ f⟨ptr⟩ ∧ heap_lookup m heap = SOME x ⇒ heap_lookup m heap2 = SOME x) ∧ v_inv conf h refs (q,f,tf,heap) ⇒
    v_inv_ck ck conf v1 (insert ptr (Thunk ev h) refs) (x,f,tf,heap2) -/
theorem v_inv_Thunk_insert_lemma {α : Type} [Nonempty α] (conf : config) (ev : thunk_mode) (h : v) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ck : Nat) (v1 : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (v : dataSem.v) (y : heap_address (word_loc α)) (q : heap_address (word_loc α)) :
    v_inv conf v1 refs (x, f, tf, heap) ∧
        INJ (FAPPLY f) (FDOM f) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap))) ∧
          IN ptr (FDOM f) ∧
            lookup ptr refs = some (bvlSem.Thunk NotEvaluated v) ∧
              heap_lookup (FAPPLY f ptr) heap = some (ThunkBlock NotEvaluated y) ∧
                v_inv conf v refs (y, f, tf, heap) ∧
                  (ev = Evaluated → dest_thunk h refs = dest_thunk_ret.NotThunk) ∧
                    heap_store (FAPPLY f ptr) [ThunkBlock ev q] heap = (heap2, True) ∧
                      heap_lookup (FAPPLY f ptr) heap2 = some (ThunkBlock ev q) ∧
                        (∀ (m : Nat) (x : heap_element (word_loc α) (tag × List (word_loc α))),
                            ¬m = FAPPLY f ptr ∧ heap_lookup m heap = some x → heap_lookup m heap2 = some x) ∧
                          v_inv conf h refs (q, f, tf, heap) →
      v_inv_ck ck conf v1 (sptree.insert ptr (bvlSem.Thunk ev h) refs) (x, f, tf, heap2) := by replayed

/- HOL4: v_inv conf v1 refs (x,f,tf,heap) ∧ INJ (FAPPLY f) (FDOM f) {a | isSomeDataElement (heap_lookup a heap)} ∧
  ptr ∈ FDOM f ∧ lookup ptr refs = SOME (Thunk NotEvaluated v) ∧
  heap_lookup f⟨ptr⟩ heap = SOME (ThunkBlock NotEvaluated y) ∧ v_inv conf v refs (y,f,tf,heap) ∧
  (ev = Evaluated ⇒ dest_thunk h refs = NotThunk) ∧ heap_store f⟨ptr⟩ [ThunkBlock ev q] heap = (heap2,T) ∧
  heap_lookup f⟨ptr⟩ heap2 = SOME (ThunkBlock ev q) ∧
  (∀m x. m ≠ f⟨ptr⟩ ∧ heap_lookup m heap = SOME x ⇒ heap_lookup m heap2 = SOME x) ∧ v_inv conf h refs (q,f,tf,heap) ⇒
  v_inv conf v1 (insert ptr (Thunk ev h) refs) (x,f,tf,heap2) -/
theorem v_inv_Thunk_insert {α : Type} [Nonempty α] (conf : config) (v1 : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (v : dataSem.v) (y : heap_address (word_loc α)) (ev : thunk_mode) (h : dataSem.v) (q : heap_address (word_loc α)) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf v1 refs (x, f, tf, heap) ∧
        INJ (FAPPLY f) (FDOM f) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap))) ∧
          IN ptr (FDOM f) ∧
            lookup ptr refs = some (bvlSem.Thunk NotEvaluated v) ∧
              heap_lookup (FAPPLY f ptr) heap = some (ThunkBlock NotEvaluated y) ∧
                v_inv conf v refs (y, f, tf, heap) ∧
                  (ev = Evaluated → dest_thunk h refs = dest_thunk_ret.NotThunk) ∧
                    heap_store (FAPPLY f ptr) [ThunkBlock ev q] heap = (heap2, True) ∧
                      heap_lookup (FAPPLY f ptr) heap2 = some (ThunkBlock ev q) ∧
                        (∀ (m : Nat) (x : heap_element (word_loc α) (tag × List (word_loc α))),
                            ¬m = FAPPLY f ptr ∧ heap_lookup m heap = some x → heap_lookup m heap2 = some x) ∧
                          v_inv conf h refs (q, f, tf, heap) →
      v_inv conf v1 (sptree.insert ptr (bvlSem.Thunk ev h) refs) (x, f, tf, heap2) := by replayed

/- HOL4: ∀heap a b h1 h2 x. heap_split a heap = SOME (h1,h2) ∧ heap_lookup b heap = SOME x ⇒ if b < a then MEM x h1 else MEM x h2 -/
theorem heap_lookup_heap_split {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (a : Nat) (b : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (x : heap_element α β) :
    heap_split a heap = some (h1, h2) ∧ heap_lookup b heap = some x →
      if b < a then MEM x h1 else MEM x h2 := by
  hol4 ⟨heap a b h1 h2 x⟩ (rpt strip_tac
  \\ drule heap_lookup_SPLIT
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ fs [GSYM APPEND_ASSOC, APPEND]
  \\ fs [heap_split_APPEND_if]
  \\ CASE_TAC
  \\ fs [GSYM NOT_LESS]
  \\ every_case_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ fs [NOT_LESS]
  \\ CCONTR_TAC
  \\ fs []
  \\ fs [heap_split_def]
  \\ Cases_on (a = heap_length ha)
  \\ fs []
  \\ rveq
  \\ fs []
  \\ rfs []
  \\ every_case_tac
  \\ fs []
  \\ rveq
  \\ fs [])

/- HOL4: ∀heap heap2 a x n. heap_store a x heap = (heap2,T) ∧ n < a ⇒ heap_lookup n heap = heap_lookup n heap2 -/
theorem heap_store_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (a : Nat) (x : List (heap_element α β)) (n : Nat) :
    heap_store a x heap = (heap2, True) ∧ n < a → heap_lookup n heap = heap_lookup n heap2 := by replayed

/- HOL4: (data_up_to n [] ⇔ n = 0) ∧ (data_up_to n (x::xs) ⇔ if n = 0 then T else if n < el_length x ∨ ¬isDataElement x then F else data_up_to (n − el_length x) xs) -/
theorem data_up_to_alt {δ γ β α : Type} [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (n : Nat) (x : heap_element γ δ) (xs : List (heap_element γ δ)) :
    data_up_to n ([] : List (heap_element α β)) = (n = 0) ∧
      data_up_to n (x :: xs) =
        if n = 0 then True else if n < el_length x ∨ ¬isDataElement x then False else data_up_to (n - el_length x) xs := by
  hol4 ⟨⟩ (fs [data_up_to_def, heap_split_def]
  \\ CASE_TAC
  \\ fs []
  \\ rpt (CASE_TAC
   \\ fs [])
  \\ rw_ []
  \\ eq_tac
  \\ rw_ [])

/- HOL4: ∀heap a b heap2 y. data_up_to a heap ∧ heap_store b [y] heap = (heap2,T) ∧ isDataElement y ⇒ data_up_to a heap2 -/
theorem data_up_to_heap_store {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (a : Nat) (b : Nat) (heap2 : List (heap_element α β)) (y : heap_element α β) :
    data_up_to a heap ∧ heap_store b [y] heap = (heap2, True) ∧ isDataElement y → data_up_to a heap2 := by replayed

/- HOL4: blocks_unique ts (all_vs refs (xs ++ RefPtr b ptr::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (ValueArray xs) refs) (xs ++ RefPtr b ptr::stack)) -/
theorem blocks_unique_update_ref (ts : Nat) (refs : spt (ref v)) (xs : List v) (b : Prop) (ptr : Nat) (stack : List v) :
    blocks_unique ts (all_vs refs (APPEND xs (v.RefPtr b ptr :: stack))) →
      blocks_unique ts (all_vs (sptree.insert ptr (ValueArray xs) refs) (APPEND xs (v.RefPtr b ptr :: stack))) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def, lookup_insert, AllCaseEqs]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (xs ++ RefPtr b ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧
  lookup ptr refs = SOME (ValueArray xs1) ∧ LENGTH xs = LENGTH xs1 ⇒
  ∃p rs roots2 heap2 u.
    roots = rs ++ Pointer p u::roots2 ∧ heap_store p [RefBlock rs] heap = (heap2,T) ∧
    abs_ml_inv conf (xs ++ RefPtr b ptr::stack) (insert ptr (ValueArray xs) refs) (roots,heap2,be,a,sp,sp1,gens) limit
      ts -/
theorem update_ref_thm {α : Type} [Nonempty α] (conf : config) (xs : List v) (b : Prop) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs1 : List v) :
    abs_ml_inv conf (APPEND xs (v.RefPtr b ptr :: stack)) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        lookup ptr refs = some (ValueArray xs1) ∧ LENGTH xs = LENGTH xs1 →
      ∃ p rs roots2 heap2 u,
        roots = APPEND rs (heap_address.Pointer p u :: roots2) ∧
          heap_store p [RefBlock rs] heap = (heap2, True) ∧
            abs_ml_inv conf (APPEND xs (v.RefPtr b ptr :: stack)) (sptree.insert ptr (ValueArray xs) refs)
              (roots, heap2, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: 0 < LENGTH xs ∧ lookup ptr refs = SOME (ValueArray xs1) ∧ blocks_unique ts (all_vs refs (xs ++ RefPtr b ptr::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (ValueArray xs1❲i ↦ HD xs❳) refs) (xs ++ RefPtr b ptr::stack)) -/
theorem blocks_unique_update_ref1 (xs : List v) (ptr : Nat) (refs : spt (ref v)) (xs1 : List v) (ts : Nat) (b : Prop) (stack : List v) (i : Nat) :
    0 < LENGTH xs ∧
        lookup ptr refs = some (ValueArray xs1) ∧ blocks_unique ts (all_vs refs (APPEND xs (v.RefPtr b ptr :: stack))) →
      blocks_unique ts
        (all_vs (sptree.insert ptr (ValueArray (LUPDATE (HD xs) i xs1)) refs) (APPEND xs (v.RefPtr b ptr :: stack))) := by replayed

/- HOL4: abs_ml_inv conf (xs ++ RefPtr b ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧
  lookup ptr refs = SOME (ValueArray xs1) ∧ i < LENGTH xs1 ∧ 0 < LENGTH xs ⇒
  ∃p rs roots2 vs1 heap2 u.
    roots = rs ++ Pointer p u::roots2 ∧ LENGTH rs = LENGTH xs ∧ heap_deref p heap = SOME vs1 ∧ LENGTH vs1 = LENGTH xs1 ∧
    heap_store p [RefBlock vs1❲i ↦ HD rs❳] heap = (heap2,T) ∧
    abs_ml_inv conf (xs ++ RefPtr b ptr::stack) (insert ptr (ValueArray xs1❲i ↦ HD xs❳) refs)
      (roots,heap2,be,a,sp,sp1,gens) limit ts -/
theorem update_ref_thm1 {α : Type} [Nonempty α] (conf : config) (xs : List v) (b : Prop) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs1 : List v) (i : Nat) :
    abs_ml_inv conf (APPEND xs (v.RefPtr b ptr :: stack)) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        lookup ptr refs = some (ValueArray xs1) ∧ i < LENGTH xs1 ∧ 0 < LENGTH xs →
      ∃ p rs roots2 vs1 heap2 u,
        roots = APPEND rs (heap_address.Pointer p u :: roots2) ∧
          LENGTH rs = LENGTH xs ∧
            heap_deref p heap = some vs1 ∧
              LENGTH vs1 = LENGTH xs1 ∧
                heap_store p [RefBlock (LUPDATE (HD rs) i vs1)] heap = (heap2, True) ∧
                  abs_ml_inv conf (APPEND xs (v.RefPtr b ptr :: stack))
                    (sptree.insert ptr (ValueArray (LUPDATE (HD xs) i xs1)) refs) (roots, heap2, be, a, sp, sp1, gens)
                    limit ts := by replayed

/- HOL4: blocks_unique ts (all_vs refs (h::RefPtr F ptr::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (Thunk ev h) refs) (h::RefPtr F ptr::stack)) -/
theorem blocks_unique_update_thunk (ts : Nat) (refs : spt (ref v)) (h : v) (ptr : Nat) (stack : List v) (ev : thunk_mode) :
    blocks_unique ts (all_vs refs (h :: v.RefPtr False ptr :: stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (bvlSem.Thunk ev h) refs) (h :: v.RefPtr False ptr :: stack)) := by replayed

/- HOL4: abs_ml_inv conf (h::RefPtr F ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧
  lookup ptr refs = SOME (Thunk NotEvaluated v) ∧ (ev = Evaluated ⇒ dest_thunk h refs = NotThunk) ⇒
  ∃p r roots2 v1 heap2 u.
    roots = r::Pointer p u::roots2 ∧ thunk_deref p heap = SOME v1 ∧ heap_store p [ThunkBlock ev r] heap = (heap2,T) ∧
    abs_ml_inv conf (h::RefPtr F ptr::stack) (insert ptr (Thunk ev h) refs) (roots,heap2,be,a,sp,sp1,gens) limit ts -/
theorem update_thunk_thm {α : Type} [Nonempty α] (conf : config) (h : v) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (v : dataSem.v) (ev : thunk_mode) :
    abs_ml_inv conf (h :: dataSem.v.RefPtr False ptr :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        lookup ptr refs = some (bvlSem.Thunk NotEvaluated v) ∧
          (ev = Evaluated → dest_thunk h refs = dest_thunk_ret.NotThunk) →
      ∃ p r roots2 v1 heap2 u,
        roots = r :: heap_address.Pointer p u :: roots2 ∧
          thunk_deref p heap = some v1 ∧
            heap_store p [ThunkBlock ev r] heap = (heap2, True) ∧
              abs_ml_inv conf (h :: dataSem.v.RefPtr False ptr :: stack) (sptree.insert ptr (bvlSem.Thunk ev h) refs)
                (roots, heap2, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: ∀ha. LENGTH x = LENGTH y ⇒ heap_store (heap_length ha) [BlockRep tag x] (ha ++ BlockRep tag y::hb) = (ha ++ BlockRep tag x::hb,T) -/
theorem heap_store_BlockRep_thm {β α : Type} [Nonempty β] [Nonempty α] (x : List (heap_address α)) (y : List (heap_address α)) (tag : Nat) (hb : List (heap_element α (data_to_word_memoryProof.tag × List β))) (ha : List (heap_element α (data_to_word_memoryProof.tag × List β))) :
    LENGTH x = LENGTH y →
      heap_store (heap_length ha) [BlockRep tag x] (APPEND ha (BlockRep tag y :: hb)) =
        (APPEND ha (BlockRep tag x :: hb), True) := by
  hol4 ⟨ha⟩ (Induct
  \\ fs [heap_store_def, heap_length_def]
  >- fs [BlockRep_def, el_length_def]
  \\ strip_tac
  \\ rpt strip_tac
  \\ fs []
  \\ hol_have (¬(el_length h + SUM (MAP el_length ha) < el_length h) ∧ el_length h ≠ 0) by_ (Cases_on h
   \\ fs [el_length_def]
   \\ decide_tac)
  \\ fs [LET_DEF])

/- HOL4: heap_lookup n (ha ++ BlockRep tag y::hb) = SOME x ⇔
  if n < heap_length ha then heap_lookup n ha = SOME x
  else if n = heap_length ha then x = BlockRep tag y
  else if heap_length ha + (LENGTH y + 1) ≤ n then heap_lookup (n − heap_length ha − (LENGTH y + 1)) hb = SOME x
  else F -/
theorem heap_lookup_BlockRep_lemma {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (ha : List (heap_element α (tag × List β))) (tag : Nat) (y : List (heap_address α)) (hb : List (heap_element α (data_to_word_memoryProof.tag × List β))) (x : heap_element α (data_to_word_memoryProof.tag × List β)) :
    (heap_lookup n (APPEND ha (BlockRep tag y :: hb)) = some x) =
      if n < heap_length ha then heap_lookup n ha = some x
      else
        if n = heap_length ha then x = BlockRep tag y
        else
          if heap_length ha + (LENGTH y + 1) ≤ n then heap_lookup (n - heap_length ha - (LENGTH y + 1)) hb = some x
          else False := by replayed

/- HOL4: LENGTH y = LENGTH h ∧ heap_lookup n heap = SOME (BlockRep tag y) ⇒
  ∃heap2.
    heap_store n [BlockRep tag h] heap = (heap2,T) ∧ heap_lookup n heap2 = SOME (BlockRep tag h) ∧ heap_length heap2 = heap_length heap ∧
    FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
    (∀xs l d. MEM (DataElement xs l d) heap2 ⇒ DataElement xs l d = BlockRep tag h ∨ MEM (DataElement xs l d) heap) ∧
    (∀a. isSomeDataElement (heap_lookup a heap2) ⇔ isSomeDataElement (heap_lookup a heap)) ∧
    ∀m x. m ≠ n ∧ heap_lookup m heap = SOME x ⇒ heap_lookup m heap2 = SOME x -/
theorem heap_store_BlockRep {β α : Type} [Nonempty β] [Nonempty α] (y : List (heap_address α)) (h : List (heap_address α)) (n : Nat) (heap : List (heap_element α (tag × List β))) (tag : Nat) :
    LENGTH y = LENGTH h ∧ heap_lookup n heap = some (BlockRep tag y) →
      ∃ heap2,
        heap_store n [BlockRep tag h] heap = (heap2, True) ∧
          heap_lookup n heap2 = some (BlockRep tag h) ∧
            heap_length heap2 = heap_length heap ∧
              FILTER isForwardPointer heap2 = FILTER isForwardPointer heap ∧
                (∀ (xs : List (heap_address α)) (l : Nat) (d : data_to_word_memoryProof.tag × List β),
                    MEM (heap_element.DataElement xs l d) heap2 →
                      heap_element.DataElement xs l d = BlockRep tag h ∨
                        MEM (heap_element.DataElement xs l d) heap) ∧
                  (∀ (a : Nat), isSomeDataElement (heap_lookup a heap2) = isSomeDataElement (heap_lookup a heap)) ∧
                    ∀ (m : Nat) (x : heap_element α (data_to_word_memoryProof.tag × List β)),
                      ¬m = n ∧ heap_lookup m heap = some x → heap_lookup m heap2 = some x := by replayed

/- HOL4: ∀ck conf v1 refs x f tf heap heap2 p tag zs.
    v_inv conf v1 refs (x,f,tf,heap) ∧ heap_lookup p heap = SOME (BlockRep tag zs) ∧ zs ≠ [] ∧ (∀t. t ∈ FDOM tf ⇒ tf⟨t⟩ ≠ p) ∧
    (∀m y. m ≠ p ∧ heap_lookup m heap = SOME y ⇒ heap_lookup m heap2 = SOME y) ⇒
    v_inv_ck ck conf v1 refs (x,f,tf,heap2) -/
theorem v_inv_BlockRep_upd_lemma {α : Type} [Nonempty α] (ck : Nat) (conf : config) (v1 : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) (p : Nat) (tag : Nat) (zs : List (heap_address (word_loc α))) :
    (v_inv conf v1 refs (x, f, tf, heap) ∧
        heap_lookup p heap = some (BlockRep tag zs) ∧
          ¬zs = [] ∧
            (∀ (t : Nat), IN t (FDOM tf) → ¬FAPPLY tf t = p) ∧
              ∀ (m : Nat) (y : heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α))),
                ¬m = p ∧ heap_lookup m heap = some y → heap_lookup m heap2 = some y) →
      v_inv_ck ck conf v1 refs (x, f, tf, heap2) := by replayed

/- HOL4: v_inv conf v1 refs (x,f,tf,hp) ∧ heap_lookup pp hp = SOME (BlockRep tg zss) ∧ zss ≠ [] ∧ (∀t. t ∈ FDOM tf ⇒ tf⟨t⟩ ≠ pp) ∧
  (∀m y. m ≠ pp ∧ heap_lookup m hp = SOME y ⇒ heap_lookup m hp2 = SOME y) ⇒
  v_inv conf v1 refs (x,f,tf,hp2) -/
theorem v_inv_BlockRep_upd {α : Type} [Nonempty α] (conf : config) (v1 : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (hp : List (heap_element (word_loc α) (tag × List (word_loc α)))) (pp : Nat) (tg : Nat) (zss : List (heap_address (word_loc α))) (hp2 : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    (v_inv conf v1 refs (x, f, tf, hp) ∧
        heap_lookup pp hp = some (BlockRep tg zss) ∧
          ¬zss = [] ∧
            (∀ (t : Nat), IN t (FDOM tf) → ¬FAPPLY tf t = pp) ∧
              ∀ (m : Nat) (y : heap_element (word_loc α) (tag × List (word_loc α))),
                ¬m = pp ∧ heap_lookup m hp = some y → heap_lookup m hp2 = some y) →
      v_inv conf v1 refs (x, f, tf, hp2) := by replayed

/- HOL4: ∀ck v1 refs y f tf heap.
    v_inv conf v1 refs (y,f,tf,heap) ∧ lookup ptr refs = SOME (MutBlock tag fin1 ll cv1 rr) ⇒
    v_inv_ck ck conf v1 (insert ptr (MutBlock tag fin2 ll cv2 rr) refs) (y,f,tf,heap) -/
theorem v_inv_MutBlock_hole_lemma {α : Type} [Nonempty α] (conf : config) (ptr : Nat) (tag : Nat) (fin1 : Prop) (ll : List v) (cv1 : v) (rr : List v) (fin2 : Prop) (cv2 : v) (ck : Nat) (v1 : v) (refs : spt (ref v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α)))) :
    v_inv conf v1 refs (y, f, tf, heap) ∧ lookup ptr refs = some (MutBlock tag fin1 ll cv1 rr) →
      v_inv_ck ck conf v1 (sptree.insert ptr (MutBlock tag fin2 ll cv2 rr) refs) (y, f, tf, heap) := by replayed

/- HOL4: ∀cnf vv rfs yy ff tff hp pp tg b1 b2 l1 c1 c2 r1.
    v_inv cnf vv rfs (yy,ff,tff,hp) ∧ lookup pp rfs = SOME (MutBlock tg b1 l1 c1 r1) ⇒ v_inv cnf vv (insert pp (MutBlock tg b2 l1 c2 r1) rfs) (yy,ff,tff,hp) -/
theorem v_inv_MutBlock_hole {α : Type} [Nonempty α] (cnf : config) (vv : v) (rfs : spt (ref v)) (yy : heap_address (word_loc α)) (ff : fmap Nat Nat) (tff : fmap Nat Nat) (hp : List (heap_element (word_loc α) (tag × List (word_loc α)))) (pp : Nat) (tg : Nat) (b1 : Prop) (b2 : Prop) (l1 : List v) (c1 : v) (c2 : v) (r1 : List v) :
    v_inv cnf vv rfs (yy, ff, tff, hp) ∧ lookup pp rfs = some (MutBlock tg b1 l1 c1 r1) →
      v_inv cnf vv (sptree.insert pp (MutBlock tg b2 l1 c2 r1) rfs) (yy, ff, tff, hp) := by
  hol4 ⟨cnf vv rfs yy ff tff hp pp tg b1 b2 l1 c1 c2 r1⟩ (metis_tac [v_inv_eq, v_inv_MutBlock_hole_lemma])

/- HOL4: lookup ptr refs = SOME (MutBlock tag fin l cv r) ∧ blocks_unique ts (all_vs refs (h::RefPtr F ptr::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (MutBlock tag fin l h r) refs) (h::RefPtr F ptr::stack)) -/
theorem blocks_unique_update_mutblock (ptr : Nat) (refs : spt (ref v)) (tag : Nat) (fin : Prop) (l : List v) (cv : v) (r : List v) (ts : Nat) (h : v) (stack : List v) :
    lookup ptr refs = some (MutBlock tag fin l cv r) ∧ blocks_unique ts (all_vs refs (h :: v.RefPtr False ptr :: stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (MutBlock tag fin l h r) refs) (h :: v.RefPtr False ptr :: stack)) := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tg fin ll cc rr) ∧ ref_edge (insert ptr (MutBlock tg fin ll h rr) refs) r1 z ∧ ¬MEM z (get_refs h) ⇒ ref_edge refs r1 z -/
theorem ref_edge_MutBlock_UPDATE (ptr : Nat) (refs : spt (ref v)) (tg : Nat) (fin : Prop) (ll : List v) (cc : v) (rr : List v) (h : v) (r1 : Nat) (z : Nat) :
    lookup ptr refs = some (MutBlock tg fin ll cc rr) ∧
        ref_edge (sptree.insert ptr (MutBlock tg fin ll h rr) refs) r1 z ∧ ¬MEM z (get_refs h) →
      ref_edge refs r1 z := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tg fin ll cc rr) ∧ reachable_refs (h::RefPtr b ptr::stack) (insert ptr (MutBlock tg fin ll h rr) refs) n ⇒
  reachable_refs (h::RefPtr b ptr::stack) refs n -/
theorem reachable_refs_MutBlock_UPDATE (ptr : Nat) (refs : spt (ref v)) (tg : Nat) (fin : Prop) (ll : List v) (cc : v) (rr : List v) (h : v) (b : Prop) (stack : List v) (n : Nat) :
    lookup ptr refs = some (MutBlock tg fin ll cc rr) ∧
        reachable_refs (h :: v.RefPtr b ptr :: stack) (sptree.insert ptr (MutBlock tg fin ll h rr) refs) n →
      reachable_refs (h :: v.RefPtr b ptr :: stack) refs n := by replayed

/- HOL4: abs_ml_inv conf (h::RefPtr F ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ lookup ptr refs = SOME (MutBlock tag F l cv r) ⇒
  ∃p rr roots2 vs1 heap2 u.
    roots = rr::Pointer p u::roots2 ∧ heap_lookup p heap = SOME (BlockRep tag vs1) ∧ LENGTH vs1 = LENGTH l + 1 + LENGTH r ∧
    heap_store p [BlockRep tag vs1❲LENGTH l ↦ rr❳] heap = (heap2,T) ∧
    abs_ml_inv conf (h::RefPtr F ptr::stack) (insert ptr (MutBlock tag F l h r) refs) (roots,heap2,be,a,sp,sp1,gens) limit ts -/
theorem update_mutblock_thm {α : Type} [Nonempty α] (conf : config) (h : v) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (tag : Nat) (l : List v) (cv : v) (r : List v) :
    abs_ml_inv conf (h :: v.RefPtr False ptr :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        lookup ptr refs = some (MutBlock tag False l cv r) →
      ∃ p rr roots2 vs1 heap2 u,
        roots = rr :: heap_address.Pointer p u :: roots2 ∧
          heap_lookup p heap = some (BlockRep tag vs1) ∧
            LENGTH vs1 = LENGTH l + 1 + LENGTH r ∧
              heap_store p [BlockRep tag (LUPDATE rr (LENGTH l) vs1)] heap = (heap2, True) ∧
                abs_ml_inv conf (h :: v.RefPtr False ptr :: stack) (sptree.insert ptr (MutBlock tag False l h r) refs)
                  (roots, heap2, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: ∀ws bs be. LENGTH (write_bytes bs ws be) = LENGTH ws -/
theorem LENGTH_write_bytes {α : Type} [Nonempty α] (ws : List (word α)) (bs : List (word (Fin 8))) (be : Prop) :
    LENGTH (write_bytes bs ws be) = LENGTH ws := by
  hol4 ⟨ws bs be⟩ (Induct
  \\ fs [write_bytes_def])
attribute [hol_ss] LENGTH_write_bytes

/- HOL4: ∀xs ys. (∀x y. MEM x xs ⇒ P x y ⇒ Q x y) ⇒ LIST_REL P xs ys ⇒ LIST_REL Q xs ys -/
theorem LIST_REL_IMP_LIST_REL {β α : Type} [Nonempty β] [Nonempty α] (P : α → β → Prop) (Q : α → β → Prop) (xs : List α) (ys : List β) :
    (∀ (x : α) (y : β), MEM x xs → P x y → Q x y) → LIST_REL P xs ys → LIST_REL Q xs ys := by replayed

/- HOL4: ∀ck w refs x f tf. v_inv conf w refs (x,f,tf,ha ++ [Bytes be fl xs ws] ++ hb) ⇒ v_inv_ck ck conf w refs (x,f,tf,ha ++ [Bytes be fl ys ws] ++ hb) -/
theorem v_inv_IMP_lemma {α : Type} [Nonempty α] (conf : config) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (fl : Prop) (xs : List (word (Fin 8))) (ws : List (word α)) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ys : List (word (Fin 8))) (ck : Nat) (w : v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) :
    v_inv conf w refs (x, f, tf, APPEND (APPEND ha [Bytes be fl xs ws]) hb) →
      v_inv_ck ck conf w refs (x, f, tf, APPEND (APPEND ha [Bytes be fl ys ws]) hb) := by replayed

/- HOL4: ∀y x f tf ha. v_inv conf y refs (x,f,tf,ha ++ [Bytes be fl xs ws] ++ hb) ⇒ v_inv conf y refs (x,f,tf,ha ++ [Bytes be fl ys ws] ++ hb) -/
theorem v_inv_IMP {α : Type} [Nonempty α] (conf : config) (refs : spt (ref v)) (be : Prop) (fl : Prop) (xs : List (word (Fin 8))) (ws : List (word α)) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ys : List (word (Fin 8))) (y : v) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    v_inv conf y refs (x, f, tf, APPEND (APPEND ha [Bytes be fl xs ws]) hb) →
      v_inv conf y refs (x, f, tf, APPEND (APPEND ha [Bytes be fl ys ws]) hb) := by
  hol4 ⟨y x f tf ha⟩ (metis_tac [v_inv_eq, v_inv_IMP_lemma])

/- HOL4: gen_state_ok a k (ha ++ [Bytes be fl xs ws] ++ hb) gens ⇒ gen_state_ok a k (ha ++ [Bytes be fl ys ws] ++ hb) gens -/
theorem gen_state_ok_update_byte {α : Type} [Nonempty α] (a : Nat) (k : Nat) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (fl : Prop) (xs : List (word (Fin 8))) (ws : List (word α)) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (gens : gen_state) (ys : List (word (Fin 8))) :
    gen_state_ok a k (APPEND (APPEND ha [Bytes be fl xs ws]) hb) gens →
      gen_state_ok a k (APPEND (APPEND ha [Bytes be fl ys ws]) hb) gens := by replayed

/- HOL4: heap_length [Bytes be fl bs ws] = LENGTH ws + 1 -/
theorem heap_length_Bytes {α : Type} [Nonempty α] (be : Prop) (fl : Prop) (bs : List (word (Fin 8))) (ws : List (word α)) :
    heap_length [Bytes be fl bs ws] = LENGTH ws + 1 := by replayed

/- HOL4: unused_space_inv a (sp + sp1) (ha ++ [Bytes be fl xs (REPLICATE ws 0w)] ++ hb) ⇒
  unused_space_inv a (sp + sp1) (ha ++ [Bytes be fl ys (REPLICATE ws 0w)] ++ hb) -/
theorem unused_space_inv_byte_update {α : Type} [Nonempty α] (a : Nat) (sp : Nat) (sp1 : Nat) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (fl : Prop) (xs : List (word (Fin 8))) (ws : Nat) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ys : List (word (Fin 8))) :
    unused_space_inv a (sp + sp1) (APPEND (APPEND ha [Bytes be fl xs (REPLICATE ws (n2w 0))]) hb) →
      unused_space_inv a (sp + sp1) (APPEND (APPEND ha [Bytes be fl ys (REPLICATE ws (n2w 0))]) hb) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (RefPtr b ptr::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (ByteArray fl ys) refs) (RefPtr b ptr::stack)) -/
theorem blocks_unique_insert_ByteArray (ts : Nat) (refs : spt (ref v)) (b : Prop) (ptr : Nat) (stack : List v) (fl : Prop) (ys : List (word (Fin 8))) :
    blocks_unique ts (all_vs refs (v.RefPtr b ptr :: stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (bvlSem.ByteArray fl ys) refs) (v.RefPtr b ptr :: stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (RefPtr b ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧
  lookup ptr refs = SOME (ByteArray fl xs) ∧ LENGTH xs = LENGTH ys ⇒
  ∃roots2 h1 h2 ws.
    roots = Pointer (heap_length h1) (Word 0w)::roots2 ∧ heap = h1 ++ [Bytes be fl xs ws] ++ h2 ∧
    LENGTH ws = LENGTH xs DIV (dimindex (:α) DIV 8) + 1 ∧
    abs_ml_inv conf (RefPtr b ptr::stack) (insert ptr (ByteArray fl ys) refs)
      (roots,h1 ++ [Bytes be fl ys ws] ++ h2,be,a,sp,sp1,gens) limit ts -/
theorem update_byte_ref_thm {α : Type} [Nonempty α] (conf : config) (b : Prop) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (fl : Prop) (xs : List (word (Fin 8))) (ys : List (word (Fin 8))) :
    abs_ml_inv conf (v.RefPtr b ptr :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        lookup ptr refs = some (bvlSem.ByteArray fl xs) ∧ LENGTH xs = LENGTH ys →
      ∃ roots2 h1 h2 ws,
        roots = heap_address.Pointer (heap_length h1) (Word (n2w 0)) :: roots2 ∧
          heap = APPEND (APPEND h1 [Bytes be fl xs ws]) h2 ∧
            LENGTH ws = LENGTH xs / (dimindex α / 8) + 1 ∧
              abs_ml_inv conf (v.RefPtr b ptr :: stack) (sptree.insert ptr (bvlSem.ByteArray fl ys) refs)
                (roots, APPEND (APPEND h1 [Bytes be fl ys ws]) h2, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: ∀a n heap h1 h2 heap2 x.
    heap_split (a + n) heap = SOME (h1,h2) ∧ heap_store_unused a n x heap = (heap2,T) ∧ unused_space_inv a (n − el_length x) heap2 ⇒
    ∃h0. h1 = h0 ++ [Unused (n − 1)] ∧ heap = h1 ++ h2 ∧ heap_length h0 = a ∧ heap2 = h0 ++ heap_expand (n − el_length x) ++ [x] ++ h2 -/
theorem heap_store_unused_thm {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (n : Nat) (heap : List (heap_element α β)) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (heap2 : List (heap_element α β)) (x : heap_element α β) :
    heap_split (a + n) heap = some (h1, h2) ∧
        heap_store_unused a n x heap = (heap2, True) ∧ unused_space_inv a (n - el_length x) heap2 →
      ∃ h0,
        h1 = APPEND h0 [heap_element.Unused (n - 1)] ∧
          heap = APPEND h1 h2 ∧
            heap_length h0 = a ∧ heap2 = APPEND (APPEND (APPEND h0 (heap_expand (n - el_length x))) [x]) h2 := by replayed

/- HOL4: ∀heap heap2 a k x n. heap_store_unused a k x heap = (heap2,T) ∧ n < a ⇒ heap_lookup n heap = heap_lookup n heap2 -/
theorem heap_store_unused_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (a : Nat) (k : Nat) (x : heap_element α β) (n : Nat) :
    heap_store_unused a k x heap = (heap2, True) ∧ n < a → heap_lookup n heap = heap_lookup n heap2 := by replayed

/- HOL4: heap_store_unused a k x heap = (heap2,T) ∧ gen_state_ok a (a + k) heap gens ⇒ gen_state_ok a (a + k − el_length x) heap2 gens -/
theorem heap_store_unused_gen_state_ok {β α : Type} [Nonempty β] [Nonempty α] (a : Nat) (k : Nat) (x : heap_element α β) (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) (gens : gen_state) :
    heap_store_unused a k x heap = (heap2, True) ∧ gen_state_ok a (a + k) heap gens →
      gen_state_ok a (a + k - el_length x) heap2 gens := by replayed

/- HOL4: blocks_unique ts (all_vs refs (xs ++ stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (ValueArray xs) refs) (xs ++ RefPtr T ptr::stack)) -/
theorem blocks_unique_new_ref (ts : Nat) (refs : spt (ref v)) (xs : List v) (stack : List v) (ptr : Nat) :
    blocks_unique ts (all_vs refs (APPEND xs stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (ValueArray xs) refs) (APPEND xs (v.RefPtr True ptr :: stack))) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (xs ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ ptr ∉ domain refs ∧ LENGTH xs + 1 ≤ sp ⇒
  ∃p rs roots2 heap2.
    roots = rs ++ roots2 ∧ LENGTH rs = LENGTH xs ∧ heap_store_unused a (sp + sp1) (RefBlock rs) heap = (heap2,T) ∧
    abs_ml_inv conf (xs ++ RefPtr T ptr::stack) (insert ptr (ValueArray xs) refs)
      (rs ++ Pointer (a + sp + sp1 − (LENGTH xs + 1)) (Word 0w)::roots2,heap2,be,a,sp − (LENGTH xs + 1),sp1,gens) limit
      ts -/
theorem new_ref_thm {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (xs : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (ptr : Nat) :
    abs_ml_inv conf (APPEND xs stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        ¬IN ptr (domain refs) ∧ LENGTH xs + ((1 : Nat) : Nat) ≤ sp →
      ∃ (p : β),
        ∃ (rs : List (heap_address (word_loc α))),
          ∃ (roots2 : List (heap_address (word_loc α))),
            ∃ (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))),
              roots = APPEND rs roots2 ∧
                LENGTH rs = LENGTH xs ∧
                  heap_store_unused a (sp + sp1) (RefBlock rs) heap = (heap2, True) ∧
                    abs_ml_inv conf (APPEND xs (v.RefPtr True ptr :: stack)) (sptree.insert ptr (ValueArray xs) refs)
                      (APPEND rs
                          (heap_address.Pointer (a + sp + sp1 - (LENGTH xs + ((1 : Nat) : Nat))) (Word (n2w (0 : Nat))) ::
                            roots2),
                        heap2, be, a, sp - (LENGTH xs + ((1 : Nat) : Nat)), sp1, gens)
                      limit ts := by replayed

/- HOL4: ∀ck v refs x f tf heap ptr.
    v_inv conf v refs (x,f,tf,heap) ∧ ptr ∉ FDOM f ∧ ptr ∉ domain refs ∧ (ev = Evaluated ⇒ dest_thunk h refs = NotThunk) ⇒
    v_inv_ck ck conf v (insert ptr (Thunk ev h) refs) (x,f,tf,heap) -/
theorem v_inv_new_Thunk_insert_lemma {α : Type} [Nonempty α] (conf : config) (ev : thunk_mode) (h : v) (ck : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) :
    v_inv conf v refs (x, f, tf, heap) ∧
        ¬IN ptr (FDOM f) ∧ ¬IN ptr (domain refs) ∧ (ev = Evaluated → dest_thunk h refs = dest_thunk_ret.NotThunk) →
      v_inv_ck ck conf v (sptree.insert ptr (bvlSem.Thunk ev h) refs) (x, f, tf, heap) := by replayed

/- HOL4: v_inv conf v refs (x,f,tf,heap) ∧ ptr ∉ FDOM f ∧ ptr ∉ domain refs ∧ (ev = Evaluated ⇒ dest_thunk h refs = NotThunk) ⇒
  v_inv conf v (insert ptr (Thunk ev h) refs) (x,f,tf,heap) -/
theorem v_inv_new_Thunk_insert {α : Type} [Nonempty α] (conf : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ptr : Nat) (ev : thunk_mode) (h : dataSem.v) :
    v_inv conf v refs (x, f, tf, heap) ∧
        ¬IN ptr (FDOM f) ∧ ¬IN ptr (domain refs) ∧ (ev = Evaluated → dest_thunk h refs = dest_thunk_ret.NotThunk) →
      v_inv conf v (sptree.insert ptr (bvlSem.Thunk ev h) refs) (x, f, tf, heap) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (v::stack)) ⇒
  blocks_unique ts (all_vs (insert ptr (Thunk ev v) refs) (v::RefPtr F ptr::stack)) -/
theorem blocks_unique_new_thunk (ts : Nat) (refs : spt (ref v)) (v : dataSem.v) (stack : List dataSem.v) (ptr : Nat) (ev : thunk_mode) :
    blocks_unique ts (all_vs refs (v :: stack)) →
      blocks_unique ts (all_vs (sptree.insert ptr (bvlSem.Thunk ev v) refs) (v :: dataSem.v.RefPtr False ptr :: stack)) := by replayed

/- HOL4: abs_ml_inv conf (v::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ ptr ∉ domain refs ∧ 2 ≤ sp ∧
  (ev = Evaluated ⇒ dest_thunk v refs = NotThunk) ⇒
  ∃p r roots2 heap2.
    roots = r::roots2 ∧ heap_store_unused a (sp + sp1) (ThunkBlock ev r) heap = (heap2,T) ∧
    abs_ml_inv conf (v::RefPtr F ptr::stack) (insert ptr (Thunk ev v) refs)
      (r::Pointer (a + sp + sp1 − 2) (Word 0w)::roots2,heap2,be,a,sp − 2,sp1,gens) limit ts -/
theorem new_thunk_thm {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (v : dataSem.v) (stack : List dataSem.v) (refs : spt (ref dataSem.v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (ptr : Nat) (ev : thunk_mode) :
    abs_ml_inv conf (v :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        ¬IN ptr (domain refs) ∧ (2 : Nat) ≤ sp ∧ (ev = Evaluated → dest_thunk v refs = dest_thunk_ret.NotThunk) →
      ∃ (p : β),
        ∃ (r : heap_address (word_loc α)),
          ∃ (roots2 : List (heap_address (word_loc α))),
            ∃ (heap2 : List (heap_element (word_loc α) (tag × List (word_loc α)))),
              roots = r :: roots2 ∧
                heap_store_unused a (sp + sp1) (ThunkBlock ev r) heap = (heap2, True) ∧
                  abs_ml_inv conf (v :: dataSem.v.RefPtr False ptr :: stack) (sptree.insert ptr (bvlSem.Thunk ev v) refs)
                    (r :: heap_address.Pointer (a + sp + sp1 - ((2 : Nat) : Nat)) (Word (n2w (0 : Nat))) :: roots2, heap2,
                      be, a, sp - ((2 : Nat) : Nat), sp1, gens)
                    limit ts := by replayed

/- HOL4: lookup ptr refs = SOME (Thunk NotEvaluated a') ∧ blocks_unique ts (all_vs refs (RefPtr F ptr::stack)) ⇒
  blocks_unique ts (all_vs refs (a'::RefPtr F ptr::stack)) -/
theorem blocks_unique_deref1 (ptr : Nat) (refs : spt (ref v)) (a' : v) (ts : Nat) (stack : List v) :
    lookup ptr refs = some (bvlSem.Thunk NotEvaluated a') ∧ blocks_unique ts (all_vs refs (v.RefPtr False ptr :: stack)) →
      blocks_unique ts (all_vs refs (a' :: v.RefPtr False ptr :: stack)) := by replayed

/- HOL4: n < LENGTH l ∧ lookup ptr refs = SOME (ValueArray l) ∧ blocks_unique ts (all_vs refs (RefPtr b ptr::stack)) ⇒
  blocks_unique ts (all_vs refs (l❲n❳::RefPtr b ptr::stack)) -/
theorem blocks_unique_deref2 (n : Nat) (l : List v) (ptr : Nat) (refs : spt (ref v)) (ts : Nat) (b : Prop) (stack : List v) :
    n < LENGTH l ∧ lookup ptr refs = some (ValueArray l) ∧ blocks_unique ts (all_vs refs (v.RefPtr b ptr :: stack)) →
      blocks_unique ts (all_vs refs (EL n l :: v.RefPtr b ptr :: stack)) := by replayed

/- HOL4: abs_ml_inv conf (RefPtr b ptr::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  ∃r roots2.
    roots = r::roots2 ∧ ptr ∈ domain refs ∧
    case THE (lookup ptr refs) of
      ValueArray vs =>
        ∀n. n < LENGTH vs ⇒
            ∃y. heap_el r n heap = (y,T) ∧
                abs_ml_inv conf (vs❲n❳::RefPtr b ptr::stack) refs (y::roots,heap,be,a,sp,sp1,gens) limit ts
    | ByteArray v2 v3 => T
    | Thunk Evaluated v => T
    | Thunk NotEvaluated v =>
      ∃y. heap_el r 0 heap = (y,T) ∧
          abs_ml_inv conf (v::RefPtr b ptr::stack) refs (y::roots,heap,be,a,sp,sp1,gens) limit ts
    | MutBlock v6 v7 v8 v9 v10 => T -/
theorem deref_thm {α : Type} [Nonempty α] (conf : config) (b : Prop) (ptr : Nat) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (v.RefPtr b ptr :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts →
      ∃ r roots2,
        roots = r :: roots2 ∧
          IN ptr (domain refs) ∧
            match THE (lookup ptr refs) with
            | .ValueArray vs =>
              ∀ (n : Nat),
                n < LENGTH vs →
                  ∃ y,
                    heap_el r n heap = (y, True) ∧
                      abs_ml_inv conf (EL n vs :: v.RefPtr b ptr :: stack) refs (y :: roots, heap, be, a, sp, sp1, gens)
                        limit ts
            | .Thunk v4 v =>
              (match v4 with
              | .Evaluated => True
              | .NotEvaluated =>
                ∃ y,
                  heap_el r 0 heap = (y, True) ∧
                    abs_ml_inv conf (v :: dataSem.v.RefPtr b ptr :: stack) refs (y :: roots, heap, be, a, sp, sp1, gens)
                      limit ts)
            | _ => True := by replayed_by_kernel

/- HOL4: i < LENGTH xs ∧ blocks_unique ts (all_vs refs (Block t0 n xs::stack)) ⇒
  blocks_unique ts (all_vs refs (xs❲i❳::Block t0 n xs::stack)) -/
theorem blocks_unique_el (i : Nat) (xs : List v) (ts : Nat) (refs : spt (ref v)) (t0 : Nat) (n : Nat) (stack : List v) :
    i < LENGTH xs ∧ blocks_unique ts (all_vs refs (v.Block t0 n xs :: stack)) →
      blocks_unique ts (all_vs refs (EL i xs :: v.Block t0 n xs :: stack)) := by replayed

/- HOL4: abs_ml_inv conf (Block t0 n xs::stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ i < LENGTH xs ⇒
  ∃r roots2 y.
    roots = r::roots2 ∧ heap_el r i heap = (y,T) ∧
    abs_ml_inv conf (xs❲i❳::Block t0 n xs::stack) refs (y::roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem el_thm {α : Type} [Nonempty α] (conf : config) (t0 : Nat) (n : Nat) (xs : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (i : Nat) :
    abs_ml_inv conf (v.Block t0 n xs :: stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ i < LENGTH xs →
      ∃ r roots2 y,
        roots = r :: roots2 ∧
          heap_el r i heap = (y, True) ∧
            abs_ml_inv conf (EL i xs :: v.Block t0 n xs :: stack) refs (y :: roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: blocks_unique ts (all_vs refs stack) ⇒
  blocks_unique ts (all_vs (insert ptr (ByteArray fl bs) refs) (RefPtr b ptr::stack)) -/
theorem blocks_unique_new_byte_alt (ts : Nat) (refs : spt (ref v)) (stack : List v) (ptr : Nat) (fl : Prop) (bs : List (word (Fin 8))) (b : Prop) :
    blocks_unique ts (all_vs refs stack) →
      blocks_unique ts (all_vs (sptree.insert ptr (bvlSem.ByteArray fl bs) refs) (v.RefPtr b ptr :: stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧
  Abbrev (ws = LENGTH bs DIV (dimindex (:α) DIV 8) + 1) ∧ ptr ∉ domain refs ∧ ws + 1 ≤ sp ⇒
  ∃heap2.
    heap_store_unused_alt a (sp + sp1) (Bytes be fl bs (REPLICATE ws 0w)) heap = (heap2,T) ∧
    abs_ml_inv conf (RefPtr b ptr::stack) (insert ptr (ByteArray fl bs) refs)
      (Pointer a (Word 0w)::roots,heap2,be,a + ws + 1,sp − (ws + 1),sp1,gens) limit ts -/
theorem new_byte_alt_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (ws : Nat) (bs : List (word (Fin 8))) (ptr : Nat) (fl : Prop) (b : Prop) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        Abbrev (ws = LENGTH bs / (dimindex α / 8) + 1) ∧ ¬IN ptr (domain refs) ∧ ws + 1 ≤ sp →
      ∃ heap2,
        heap_store_unused_alt a (sp + sp1) (Bytes be fl bs (REPLICATE ws (n2w 0))) heap = (heap2, True) ∧
          abs_ml_inv conf (v.RefPtr b ptr :: stack) (sptree.insert ptr (bvlSem.ByteArray fl bs) refs)
            (heap_address.Pointer a (Word (n2w 0)) :: roots, heap2, be, a + ws + 1, sp - (ws + 1), sp1, gens) limit ts := by replayed

/- HOL4: abs_ml_inv conf (RefPtr T p1::RefPtr T p2::stack) refs (r1::r2::roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  (p1 = p2 ⇔ r1 = r2) ∧ ∃p1 p2. r1 = Pointer p1 (Word 0w) ∧ r2 = Pointer p2 (Word 0w) -/
theorem ref_eq_thm {α : Type} [Nonempty α] (conf : config) (p1 : Nat) (p2 : Nat) (stack : List v) (refs : spt (ref v)) (r1 : heap_address (word_loc α)) (r2 : heap_address (word_loc α)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (v.RefPtr True p1 :: v.RefPtr True p2 :: stack) refs (r1 :: r2 :: roots, heap, be, a, sp, sp1, gens)
        limit ts →
      (p1 = p2) = (r1 = r2) ∧
        ∃ p1 p2, r1 = heap_address.Pointer p1 (Word (n2w 0)) ∧ r2 = heap_address.Pointer p2 (Word (n2w 0)) := by
  hol4 ⟨⟩ (fs [abs_ml_inv_def, bc_stack_ref_inv_def]
  \\ rpt strip_tac
  \\ fs [v_inv_RefPtr_T, INJ_DEF]
  \\ res_tac
  \\ fs []
  \\ fs []
  \\ eq_tac
  \\ rw_ []
  \\ fs [])

/- HOL4: abs_ml_inv conf (Number i1::Number i2::stack) refs (r1::r2::roots,heap,be,a,sp,sp1,gens) limit ts ∧
  small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  (i1 = i2 ⇔ r1 = r2) ∧ r1 = Data (Word (Smallnum i1)) ∧ r2 = Data (Word (Smallnum i2)) -/
theorem num_eq_thm {α : Type} [Nonempty α] (conf : config) (i1 : Int) (i2 : Int) (stack : List v) (refs : spt (ref v)) (r1 : heap_address (word_loc α)) (r2 : heap_address (word_loc α)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (v.Number i1 :: v.Number i2 :: stack) refs (r1 :: r2 :: roots, heap, be, a, sp, sp1, gens) limit ts ∧
        small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      (i1 = i2) = (r1 = r2) ∧ r1 = heap_address.Data (Word (Smallnum i1)) ∧ r2 = heap_address.Data (Word (Smallnum i2)) := by replayed

/- HOL4: Smallnum i = i2w (2 * i) -/
theorem Smallnum_i2w {α : Type} [Nonempty α] (i : Int) : (Smallnum i : word α) = i2w (int_of_num 2 * i) := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ INT_MIN (:α) ≤ 2 * i ∧ 2 * i ≤ INT_MAX (:α) -/
theorem small_int_IMP_MIN_MAX {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      integer_word.INT_MIN α ≤ int_of_num 2 * i ∧ int_of_num 2 * i ≤ integer_word.INT_MAX α := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  (i1 < i2 ⇔ Smallnum i1 < Smallnum i2) -/
theorem num_less_thm {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      (i1 < i2) = word_lt (Smallnum i1 : word α) (Smallnum i2) := by
  hol4 ⟨⟩ (fs [integer_word.WORD_LTi, Smallnum_i2w]
  \\ strip_tac
  \\ imp_res_tac small_int_IMP_MIN_MAX
  \\ fs [integer_word.w2i_i2w]
  \\ decide_tac)

/- HOL4: good_dimindex (:α) ⇒ small_num (dimindex (:α) = 64) = small_int (dimindex (:α)) -/
theorem small_num_small_int {α : Type} [Nonempty α] :
    good_dimindex α → small_num (dimindex α = 64) = small_int (dimindex α) := by replayed
attribute [hol_ss] small_num_small_int

/- HOL4: b ≠ 0 ∧ ABS r < ABS b ⇒
  (let
     adjust = (r ≠ 0 ∧ (r < 0 ⇎ b < 0));
     q' = if adjust then q − 1 else q;
     r' = if adjust then r + b else r
   in
     q * b + r = q' * b + r' ∧ if b < 0 then b < r' ∧ r' ≤ 0 else 0 ≤ r' ∧ r' < b) -/
theorem signed_floor_decomposition (b : Int) (r : Int) (q : Int) :
    ¬b = int_of_num 0 ∧ ABS r < ABS b →
      let adjust := ¬r = int_of_num 0 ∧ ¬(r < int_of_num 0) = (b < int_of_num 0);
      let q' := if adjust then q - int_of_num 1 else q;
      let r' := if adjust then r + b else r;
      q * b + r = q' * b + r' ∧ if b < int_of_num 0 then b < r' ∧ r' ≤ int_of_num 0 else int_of_num 0 ≤ r' ∧ r' < b := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ []
  \\ Cases_on (b < 0)
  \\ Cases_on (r < 0)
  \\ Cases_on (r = 0)
  \\ gvs [integer.INT_ABS, integer.INT_SUB_RDISTRIB]
  \\ decide_tac)

/- HOL4: b ≠ 0 ⇒
  (let
     adjust = (a rem b ≠ 0 ∧ (a rem b < 0 ⇎ b < 0))
   in
     a / b = (if adjust then a quot b − 1 else a quot b) ∧ a % b = if adjust then a rem b + b else a rem b) -/
theorem signed_floor_divmod (b : Int) (a : Int) :
    ¬b = int_of_num 0 →
      let adjust := ¬int_rem a b = int_of_num 0 ∧ ¬(int_rem a b < int_of_num 0) = (b < int_of_num 0);
      (int_div a b = if adjust then int_quot a b - int_of_num 1 else int_quot a b) ∧
        int_mod a b = if adjust then int_rem a b + b else int_rem a b := by replayed

/- HOL4: b ≠ 0 ⇒ 2 * a quot (2 * b) = a quot b ∧ (2 * a) rem (2 * b) = 2 * a rem b -/
theorem tagged_quot_rem (b : Int) (a : Int) :
    ¬b = int_of_num 0 →
      int_quot (int_of_num 2 * a) (int_of_num 2 * b) = int_quot a b ∧
        int_rem (int_of_num 2 * a) (int_of_num 2 * b) = int_of_num 2 * int_rem a b := by replayed

/- HOL4: good_dimindex (:α) ⇒ (w2i (Smallnum i) = 2 * i ⇔ small_int (dimindex (:α)) i) -/
theorem small_int_w2i_Smallnum {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α → (w2i (Smallnum i : word α) = int_of_num 2 * i) = small_int (dimindex α) i := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ Smallnum i ≫ 1 = i2w i ∧ w2i (Smallnum i ≫ 1) = i -/
theorem small_int_Smallnum_asr {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      (word_asr (Smallnum i) 1 : word α) = i2w i ∧ w2i (word_asr (Smallnum i) 1 : word α) = i := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ⇒
  Smallnum i ≫ 1 * Smallnum j = Smallnum (i * j) ∧
  (w2i (Smallnum i ≫ 1 * Smallnum j) = w2i (Smallnum i ≫ 1) * w2i (Smallnum j) ⇔ small_int (dimindex (:α)) (i * j)) -/
theorem small_int_Smallnum_imul {α : Type} [Nonempty α] (i : Int) (j : Int) :
    good_dimindex α ∧ small_int (dimindex α) i ∧ small_int (dimindex α) j →
      (word_mul (word_asr (Smallnum i) 1) (Smallnum j) : word α) = Smallnum (i * j) ∧
        (w2i (word_mul (word_asr (Smallnum i) 1) (Smallnum j) : word α) =
            w2i (word_asr (Smallnum i) 1 : word α) * w2i (Smallnum j : word α)) =
          small_int (dimindex α) (i * j) := by replayed

/- HOL4: b ≠ 0 ⇒ ABS (a quot b) ≤ ABS a -/
theorem signed_quot_abs_le (b : Int) (a : Int) : ¬b = int_of_num 0 → ABS (int_quot a b) ≤ ABS a := by replayed

/- HOL4: small_int bits a ∧ b ≠ 0 ⇒ -&(2 ** bits DIV 4) ≤ a quot b ∧ a quot b ≤ &(2 ** bits DIV 4) -/
theorem small_int_quot_bounds (bits : Nat) (a : Int) (b : Int) :
    small_int bits a ∧ ¬b = int_of_num 0 →
      -int_of_num (2 ^ bits / 4) ≤ int_quot a b ∧ int_quot a b ≤ int_of_num (2 ^ bits / 4) := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) a ∧ b ≠ 0 ⇒ w2i (i2w (a quot b)) = a quot b -/
theorem small_int_quot_w2i {α : Type} [Nonempty α] (a : Int) (b : Int) :
    good_dimindex α ∧ small_int (dimindex α) a ∧ ¬b = int_of_num 0 → w2i (i2w (int_quot a b) : word α) = int_quot a b := by replayed

/- HOL4: small_int bits b ∧ b ≠ 0 ⇒ small_int bits (a rem b) -/
theorem small_int_rem (bits : Nat) (b : Int) (a : Int) :
    small_int bits b ∧ ¬b = int_of_num 0 → small_int bits (int_rem a b) := by replayed

/- HOL4: small_int bits b ∧ b ≠ 0 ⇒ small_int bits (a % b) -/
theorem small_int_mod (bits : Nat) (b : Int) (a : Int) :
    small_int bits b ∧ ¬b = int_of_num 0 → small_int bits (int_mod a b) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule integer.INT_MOD_BOUNDS
  \\ disch_then (qspecl_then [a] assume_tac)
  \\ Cases_on (b < 0)
  \\ fs [small_int_def]
  \\ decide_tac)

/- HOL4: b ≠ 0 ⇒ ABS (a / b) ≤ ABS a -/
theorem signed_div_abs_le (b : Int) (a : Int) : ¬b = int_of_num 0 → ABS (int_div a b) ≤ ABS a := by replayed

/- HOL4: small_int bits a ∧ b ≠ 0 ⇒ -&(2 ** bits DIV 4) ≤ a / b ∧ a / b ≤ &(2 ** bits DIV 4) -/
theorem small_int_div_bounds (bits : Nat) (a : Int) (b : Int) :
    small_int bits a ∧ ¬b = int_of_num 0 →
      -int_of_num (2 ^ bits / 4) ≤ int_div a b ∧ int_div a b ≤ int_of_num (2 ^ bits / 4) := by replayed

/- HOL4: good_dimindex (:α) ∧ -&(2 ** dimindex (:α) DIV 4) ≤ q ∧ q ≤ &(2 ** dimindex (:α) DIV 4) ⇒
  (i2w q ⋙ (dimindex (:α) − 2) = 1w ⇔ ¬small_int (dimindex (:α)) q) -/
theorem small_int_quotient_check {α : Type} [Nonempty α] (q : Int) :
    good_dimindex α ∧
        -int_of_num ((2 : Nat) ^ dimindex α / (4 : Nat)) ≤ q ∧ q ≤ int_of_num ((2 : Nat) ^ dimindex α / (4 : Nat)) →
      ((word_lsr (i2w q) (dimindex α - (2 : Nat)) : word α) = n2w 1) = ¬small_int (dimindex α) q := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ (word_msb (Smallnum i) ⇔ i < 0) -/
theorem small_int_Smallnum_msb {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i → word_msb (Smallnum i : word α) = (i < int_of_num 0) := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ⇒
  (word_cmp Less (Smallnum i ⊕ Smallnum j) 0w ⇔ (i < 0 ⇎ j < 0)) -/
theorem small_int_Smallnum_xor_sign {α : Type} [Nonempty α] (i : Int) (j : Int) :
    good_dimindex α ∧ small_int (dimindex α) i ∧ small_int (dimindex α) j →
      word_cmp asm.Less (word_xor (Smallnum i) (Smallnum j) : word α) (n2w 0) = ¬(i < int_of_num 0) = (j < int_of_num 0) := by replayed

/- HOL4: good_dimindex (:α) ∧ index_in_bounds NONE i ⇒ small_int (dimindex (:α)) i -/
theorem index_in_bounds_NONE_small_int {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ index_in_bounds none i → small_int (dimindex α) i := by
  hol4 ⟨⟩ (rw_ [misc.good_dimindex_def, semanticPrimitives.index_in_bounds_def, small_int_def]
  \\ fs []
  \\ decide_tac)

/- HOL4: ∀refs stack stack'. PERM stack stack' ⇒ all_ts refs stack = all_ts refs stack' -/
theorem all_ts_permute (refs : spt (ref v)) (stack : List v) (stack' : List v) :
    PERM stack stack' → all_ts refs stack = all_ts refs stack' := by replayed

/- HOL4: ∀x y refs n. reachable_refs y refs n ∧ set y ⊆ set x ⇒ reachable_refs x refs n -/
theorem reachable_refs_stack_subset (x : List v) (y : List v) (refs : spt (ref v)) (n : Nat) :
    reachable_refs y refs n ∧ SUBSET (LIST_TO_SET y) (LIST_TO_SET x) → reachable_refs x refs n := by replayed

/- HOL4: ∀xs h0 h1 x. MEM (h0,h1) xs ∧ MEM x (v_all_vs [h0]) ⇒ MEM x (v_all_vs (MAP FST xs)) -/
theorem MEM_v_all_vs_FST {α : Type} [Nonempty α] (xs : List (v × α)) (h0 : v) (h1 : α) (x : v) :
    MEM (h0, h1) xs ∧ MEM x (v_all_vs [h0]) → MEM x (v_all_vs (MAP Prod.fst xs)) := by
  hol4 ⟨xs h0 h1 x⟩ (Induct
  \\ gvs [v_all_vs_def]
  \\ rw_ []
  \\ gvs []
  \\ once_rewrite_tac [CONS_APPEND]
  \\ once_rewrite_tac [v_all_vs_append]
  \\ gvs []
  \\ disj2_tac
  \\ gvs []
  \\ last_x_assum irule
  \\ gvs []
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ∀ys xs x. set ys ⊆ set xs ∧ MEM x (v_all_vs (MAP FST ys)) ⇒ MEM x (v_all_vs (MAP FST xs)) -/
theorem MEM_v_all_vs_SUBSET {α : Type} [Nonempty α] (ys : List (v × α)) (xs : List (v × α)) (x : v) :
    SUBSET (LIST_TO_SET ys) (LIST_TO_SET xs) ∧ MEM x (v_all_vs (MAP Prod.fst ys)) →
      MEM x (v_all_vs (MAP Prod.fst xs)) := by replayed

/- HOL4: set ys ⊆ set xs ∧ blocks_unique ts (all_vs refs (MAP FST xs ++ stack)) ⇒
  blocks_unique ts (all_vs refs (MAP FST ys ++ stack)) -/
theorem blocks_unique_stack_permute {α : Type} [Nonempty α] (ys : List (v × α)) (xs : List (v × α)) (ts : Nat) (refs : spt (ref v)) (stack : List v) :
    SUBSET (LIST_TO_SET ys) (LIST_TO_SET xs) ∧ blocks_unique ts (all_vs refs (APPEND (MAP Prod.fst xs) stack)) →
      blocks_unique ts (all_vs refs (APPEND (MAP Prod.fst ys) stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ imp_res_tac MEM_v_all_vs_SUBSET
  \\ gvs []
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ∀xs ys.
    abs_ml_inv conf (MAP FST xs ++ stack) refs (MAP SND xs ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧ set ys ⊆ set xs ⇒
    abs_ml_inv conf (MAP FST ys ++ stack) refs (MAP SND ys ++ roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem abs_ml_inv_stack_permute {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs : List (v × heap_address (word_loc α))) (ys : List (v × heap_address (word_loc α))) :
    abs_ml_inv conf (APPEND (MAP Prod.fst xs) stack) refs (APPEND (MAP Prod.snd xs) roots, heap, be, a, sp, sp1, gens)
          limit ts ∧
        SUBSET (LIST_TO_SET ys) (LIST_TO_SET xs) →
      abs_ml_inv conf (APPEND (MAP Prod.fst ys) stack) refs (APPEND (MAP Prod.snd ys) roots, heap, be, a, sp, sp1, gens)
        limit ts := by replayed

/- HOL4: abs_ml_inv conf (xs ++ stack) refs (rs ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH xs = LENGTH rs ⇒
  abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem pop_thm {α : Type} [Nonempty α] (conf : config) (xs : List v) (stack : List v) (refs : spt (ref v)) (rs : List (heap_address (word_loc α))) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND xs stack) refs (APPEND rs roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH xs = LENGTH rs →
      abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: blocks_unique ts (all_vs refs (xs ++ stack)) ⇒ blocks_unique ts (all_vs refs (xs ++ xs ++ stack)) -/
theorem blocks_unique_duplicate (ts : Nat) (refs : spt (ref v)) (xs : List v) (stack : List v) :
    blocks_unique ts (all_vs refs (APPEND xs stack)) → blocks_unique ts (all_vs refs (APPEND (APPEND xs xs) stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: abs_ml_inv conf (xs ++ stack) refs (rs ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧ LENGTH xs = LENGTH rs ⇒
  abs_ml_inv conf (xs ++ xs ++ stack) refs (rs ++ rs ++ roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem duplicate_thm {α : Type} [Nonempty α] (conf : config) (xs : List v) (stack : List v) (refs : spt (ref v)) (rs : List (heap_address (word_loc α))) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND xs stack) refs (APPEND rs roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH xs = LENGTH rs →
      abs_ml_inv conf (APPEND (APPEND xs xs) stack) refs (APPEND (APPEND rs rs) roots, heap, be, a, sp, sp1, gens) limit
        ts := by replayed

/- HOL4: abs_ml_inv conf (x1::stack) refs (r1::roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  abs_ml_inv conf (x1::x1::stack) refs (r1::r1::roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem duplicate1_thm {α : Type} [Nonempty α] (conf : config) (x1 : v) (stack : List v) (refs : spt (ref v)) (r1 : heap_address (word_loc α)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (x1 :: stack) refs (r1 :: roots, heap, be, a, sp, sp1, gens) limit ts →
      abs_ml_inv conf (x1 :: x1 :: stack) refs (r1 :: r1 :: roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: blocks_unique ts (all_vs refs (xs1 ++ xs2 ++ xs3 ++ stack)) ⇒
  blocks_unique ts (all_vs refs (xs1 ++ xs3 ++ xs2 ++ stack)) -/
theorem blocks_unique_move (ts : Nat) (refs : spt (ref v)) (xs1 : List v) (xs2 : List v) (xs3 : List v) (stack : List v) :
    blocks_unique ts (all_vs refs (APPEND (APPEND (APPEND xs1 xs2) xs3) stack)) →
      blocks_unique ts (all_vs refs (APPEND (APPEND (APPEND xs1 xs3) xs2) stack)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ∀xs1 rs1 xs2 rs2 xs3 rs3.
    abs_ml_inv conf (xs1 ++ xs2 ++ xs3 ++ stack) refs (rs1 ++ rs2 ++ rs3 ++ roots,heap,be,a,sp,sp1,gens) limit ts ∧
    LENGTH xs1 = LENGTH rs1 ∧ LENGTH xs2 = LENGTH rs2 ∧ LENGTH xs3 = LENGTH rs3 ⇒
    abs_ml_inv conf (xs1 ++ xs3 ++ xs2 ++ stack) refs (rs1 ++ rs3 ++ rs2 ++ roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem move_thm {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (xs1 : List v) (rs1 : List (heap_address (word_loc α))) (xs2 : List v) (rs2 : List (heap_address (word_loc α))) (xs3 : List v) (rs3 : List (heap_address (word_loc α))) :
    abs_ml_inv conf (APPEND (APPEND (APPEND xs1 xs2) xs3) stack) refs
          (APPEND (APPEND (APPEND rs1 rs2) rs3) roots, heap, be, a, sp, sp1, gens) limit ts ∧
        LENGTH xs1 = LENGTH rs1 ∧ LENGTH xs2 = LENGTH rs2 ∧ LENGTH xs3 = LENGTH rs3 →
      abs_ml_inv conf (APPEND (APPEND (APPEND xs1 xs3) xs2) stack) refs
        (APPEND (APPEND (APPEND rs1 rs3) rs2) roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: abs_ml_inv conf (xs1 ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  ∃rs1 roots1. roots = rs1 ++ roots1 ∧ LENGTH rs1 = LENGTH xs1 -/
theorem split1_thm {α : Type} [Nonempty α] (conf : config) (xs1 : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND xs1 stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts →
      ∃ rs1 roots1, roots = APPEND rs1 roots1 ∧ LENGTH rs1 = LENGTH xs1 := by replayed

/- HOL4: abs_ml_inv conf (xs1 ++ xs2 ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  ∃rs1 rs2 roots1. roots = rs1 ++ rs2 ++ roots1 ∧ LENGTH rs1 = LENGTH xs1 ∧ LENGTH rs2 = LENGTH xs2 -/
theorem split2_thm {α : Type} [Nonempty α] (conf : config) (xs1 : List v) (xs2 : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND (APPEND xs1 xs2) stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts →
      ∃ rs1 rs2 roots1, roots = APPEND (APPEND rs1 rs2) roots1 ∧ LENGTH rs1 = LENGTH xs1 ∧ LENGTH rs2 = LENGTH xs2 := by replayed

/- HOL4: abs_ml_inv conf (xs1 ++ xs2 ++ xs3 ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇒
  ∃rs1 rs2 rs3 roots1.
    roots = rs1 ++ rs2 ++ rs3 ++ roots1 ∧ LENGTH rs1 = LENGTH xs1 ∧ LENGTH rs2 = LENGTH xs2 ∧ LENGTH rs3 = LENGTH xs3 -/
theorem split3_thm {α : Type} [Nonempty α] (conf : config) (xs1 : List v) (xs2 : List v) (xs3 : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND (APPEND (APPEND xs1 xs2) xs3) stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts →
      ∃ rs1 rs2 rs3 roots1,
        roots = APPEND (APPEND (APPEND rs1 rs2) rs3) roots1 ∧
          LENGTH rs1 = LENGTH xs1 ∧ LENGTH rs2 = LENGTH xs2 ∧ LENGTH rs3 = LENGTH xs3 := by replayed

/- HOL4: abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ small_int (dimindex (:α)) i ⇒
  abs_ml_inv conf (Number i::stack) refs (Data (Word (Smallnum i))::roots,heap,be,a,sp,sp1,gens) limit ts -/
theorem abs_ml_inv_Num {α : Type} [Nonempty α] (conf : config) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (i : Int) :
    abs_ml_inv conf stack refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧ small_int (dimindex α) i →
      abs_ml_inv conf (v.Number i :: stack) refs
        (heap_address.Data (Word (Smallnum i)) :: roots, heap, be, a, sp, sp1, gens) limit ts := by replayed

/- HOL4: heap_store_unused a sp' x heap = (heap2,T) ⇒ heap_length heap2 = heap_length heap -/
theorem heap_store_unused_IMP_length {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (sp' : Nat) (x : heap_element α β) (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) :
    heap_store_unused a sp' x heap = (heap2, True) → heap_length heap2 = heap_length heap := by
  hol4 ⟨⟩ (fs [heap_store_unused_def]
  \\ CASE_TAC
  \\ fs []
  \\ imp_res_tac heap_lookup_SPLIT
  \\ fs []
  \\ fs [GSYM APPEND_ASSOC, APPEND, heap_store_lemma]
  \\ rw_ []
  \\ fs []
  \\ fs [heap_length_APPEND, el_length_def, heap_length_def])

/- HOL4: heap_store_unused_alt a sp' x heap = (heap2,T) ⇒ heap_length heap2 = heap_length heap -/
theorem heap_store_unused_alt_IMP_length {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (sp' : Nat) (x : heap_element α β) (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) :
    heap_store_unused_alt a sp' x heap = (heap2, True) → heap_length heap2 = heap_length heap := by
  hol4 ⟨⟩ (fs [heap_store_unused_alt_def]
  \\ CASE_TAC
  \\ fs []
  \\ imp_res_tac heap_lookup_SPLIT
  \\ fs []
  \\ fs [GSYM APPEND_ASSOC, APPEND, heap_store_lemma]
  \\ rw_ []
  \\ fs []
  \\ fs [heap_length_APPEND, el_length_def, heap_length_def])

/- HOL4: b2w T = 1w ∧ b2w F = 0w -/
theorem b2w_def {α β : Type} [Nonempty α] [Nonempty β] :
    (b2w True : word α) = n2w 1 ∧ (b2w False : word β) = n2w 0 := by
  hol4 ⟨⟩ (EVAL_TAC)

/- HOL4: 2 < dimindex (:α) ∧ 2 < k ⇒ (word_bit 2 (n2w (len * 2 ** k + tag * 4 + 3)) ⇔ ODD tag) -/
theorem shifted_header_bit_2 {α : Type} [Nonempty α] (k : Nat) (len : Nat) (tag : Nat) :
    2 < dimindex α ∧ 2 < k → word_bit 2 (n2w (len * (2 : Nat) ^ k + tag * (4 : Nat) + (3 : Nat)) : word α) = ODD tag := by replayed

/- HOL4: good_dimindex (:α) ∧ conf.len_size + 2 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒
  (word_bit 2 (n2w (make_header conf tag len)) ⇔ ODD tag) -/
theorem make_header_bit_2 {α : Type} [Nonempty α] (conf : config) (tag : Nat) (len : Nat) :
    good_dimindex α ∧
        data_to_word.recordtype.config.seldef.len_size conf + (2 : Nat) < dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      word_bit 2 (n2w (make_header conf tag len) : word α) = ODD tag := by replayed

/- HOL4: conf.len_size + 5 < dimindex (:α) ∧ arch_width_bits conf.arch_width = dimindex (:α) ⇒ word_bit 2 (n2w (make_byte_header conf b len)) -/
theorem byte_header_bit_2 {α : Type} [Nonempty α] (conf : config) (b : Prop) (len : Nat) :
    data_to_word.recordtype.config.seldef.len_size conf + (5 : Nat) < dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      word_bit 2 (n2w (make_byte_header conf b len) : word α) := by replayed

/- HOL4: word_payload l5 n5 tag r conf = (h,ts,T) ∧ good_dimindex (:α) ∧ conf.len_size + 5 < dimindex (:α) ∧
  arch_width_bits conf.arch_width = dimindex (:α) ⇒
  n5 = LENGTH ts ∧ if word_bit 2 h then l5 = [] else ts = MAP (word_addr conf) l5 -/
theorem word_payload_T_IMP {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address (word_loc β))) (n5 : Nat) (tag : data_to_word_memoryProof.tag) (r : List (word_loc β)) (conf : config) (h : word α) (ts : List (word_loc β)) :
    word_payload l5 n5 tag r conf = (h, ts, True) ∧
        good_dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size conf + 5 < dimindex α ∧
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width conf) = dimindex α →
      n5 = LENGTH ts ∧ if word_bit 2 h then l5 = [] else ts = MAP (word_addr conf) l5 := by replayed

/- HOL4: gen_starts_in_store c gens x ⇒ ∃w. x = SOME (Word w) -/
theorem gen_starts_in_store_IMP {α : Type} [Nonempty α] (c : config) (gens : gen_state) (x : Option (word_loc α)) :
    gen_starts_in_store c gens x → ∃ w, x = some (Word w) := by
  hol4 ⟨⟩ (Cases_on x
  \\ Cases_on gens
  \\ fs [gen_starts_in_store_def]
  \\ Cases_on x'
  \\ fs [gen_starts_in_store_def])

/- HOL4: x = SOME w ⇒ THE x = w -/
theorem IMP_THE_EQ {α : Type} [Nonempty α] (x : Option α) (w : α) : x = some w → THE x = w := by
  hol4 ⟨⟩ (fs [])

/- HOL4: ∀xs. LIST_REL P (MAP f xs) (MAP g xs) ⇔ EVERY (λx. P (f x) (g x)) xs -/
theorem EVERY2_MAP_MAP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (P : β → γ → Prop) (f : α → β) (g : α → γ) (xs : List α) :
    LIST_REL P (MAP f xs) (MAP g xs) = EVERY (fun x => P (f x) (g x)) xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [])

/- HOL4: ∀xs x. MEM x xs ⇔ ∃n. n < LENGTH xs ∧ xs❲n❳ = x ∧ ∀m. m < n ⇒ xs❲m❳ ≠ xs❲n❳ -/
theorem MEM_FIRST_EL {α : Type} [Nonempty α] (xs : List α) (x : α) :
    MEM x xs = ∃ n, n < LENGTH xs ∧ EL n xs = x ∧ ∀ (m : Nat), m < n → ¬EL m xs = EL n xs := by replayed

/- HOL4: ∀xs hs n.
    n < LENGTH xs ∧ LENGTH hs = LENGTH xs ∧ (∀m. m < n ⇒ xs❲m❳ ≠ xs❲n❳) ⇒ ALOOKUP (ZIP (xs,hs)) xs❲n❳ = SOME hs❲n❳ -/
theorem ALOOKUP_ZIP_EL {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (hs : List β) (n : Nat) :
    (n < LENGTH xs ∧ LENGTH hs = LENGTH xs ∧ ∀ (m : Nat), m < n → ¬EL m xs = EL n xs) →
      ALOOKUP (ZIP (xs, hs)) (EL n xs) = some (EL n hs) := by replayed

/- HOL4: (∀x. MEM x ys ⇒ MEM x xs) ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs xs ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ys -/
theorem word_ml_inv_rearrange {α : Type} [Nonempty α] (ys : List (v × word_loc α)) (xs : List (v × word_loc α)) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) :
    (∀ (x : v × word_loc α), MEM x ys → MEM x xs) →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs xs →
        word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs ys := by replayed

/- HOL4: (∀x. MEM x ys ⇒ MEM x xs) ⇒ memory_rel c be ts refs sp st m dm xs ⇒ memory_rel c be ts refs sp st m dm ys -/
theorem memory_rel_rearrange {α : Type} [Nonempty α] (ys : List (v × word_loc α)) (xs : List (v × word_loc α)) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) :
    (∀ (x : v × word_loc α), MEM x ys → MEM x xs) →
      memory_rel c be ts refs sp st m dm xs → memory_rel c be ts refs sp st m dm ys := by
  hol4 ⟨⟩ (fs [memory_rel_def]
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs []
  \\ qpat_x_assum (word_ml_inv _ _ _ _ _ _) mp_tac
  \\ match_mp_tac word_ml_inv_rearrange
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm (x::xs) ⇒ memory_rel c be ts refs sp st m dm xs -/
theorem memory_rel_tl {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (x : v × word_loc α) (xs : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm (x :: xs) → memory_rel c be ts refs sp st m dm xs := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs [])

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ws ∧ good_dimindex (:α) ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs ((Unit,Word 0w)::ws) -/
theorem word_ml_inv_Unit {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (ws : List (v × word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs ws ∧ good_dimindex α →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs ((dataSem.Unit, Word (n2w 0)) :: ws) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm xs ∧ good_dimindex (:α) ⇒ memory_rel c be ts refs sp st m dm ((Unit,Word 0w)::xs) -/
theorem memory_rel_Unit {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm xs ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm ((dataSem.Unit, Word (n2w 0)) :: xs) := by
  hol4 ⟨⟩ (fs [memory_rel_def]
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs []
  \\ match_mp_tac word_ml_inv_Unit
  \\ fs [])

/- HOL4: get_lowerbits conf a ⋙ shift_length conf = 0w -/
theorem get_lowerbits_LSL_shift_length {α : Type} [Nonempty α] (conf : config) (a : word_loc α) :
    word_lsr (get_lowerbits conf a) (shift_length conf) = n2w 0 := by replayed

/- HOL4: ∀w. (0 -- 0) w ‖ 1w = 1w -/
theorem or_1 {α : Type} [Nonempty α] (w : word α) : word_or (word_bits 0 0 w) (n2w 1) = n2w 1 := by replayed

/- HOL4: heap_length heap ≤ dimword (:α) DIV 2 ** shift_length c ∧ heap_lookup n heap = SOME anything ∧
  FLOOKUP st CurrHeap = SOME (Word curr) ∧ good_dimindex (:α) ⇒
  get_real_simple_addr c st (get_addr c n w) = SOME (curr + n2w n * bytes_in_word) ∧
  get_real_addr c st (get_addr c n w) = SOME (curr + n2w n * bytes_in_word) -/
theorem get_real_addr_get_addr {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element β γ)) (c : config) (n : Nat) (anything : heap_element β γ) (st : fmap store_name (word_loc α)) (curr : word α) (w : word_loc α) :
    heap_length heap ≤ dimword α / 2 ^ shift_length c ∧
        heap_lookup n heap = some anything ∧ FLOOKUP st CurrHeap = some (Word curr) ∧ good_dimindex α →
      get_real_simple_addr c st (get_addr c n w) = some (word_add curr (word_mul (n2w n) bytes_in_word)) ∧
        get_real_addr c st (get_addr c n w) = some (word_add curr (word_mul (n2w n) bytes_in_word)) := by replayed

/- HOL4: good_dimindex (:α) ⇒ get_real_offset (n2w (2 * index)) = SOME (bytes_in_word + n2w index * bytes_in_word) -/
theorem get_real_offset_thm {α : Type} [Nonempty α] (index : Nat) :
    good_dimindex α →
      (get_real_offset (n2w ((2 : Nat) * index)) : Option (word α)) =
        some (word_add bytes_in_word (word_mul (n2w index) bytes_in_word)) := by
  hol4 ⟨⟩ (fs [misc.good_dimindex_def, dimword_def]
  \\ rw_ []
  \\ fs [get_real_offset_def, bytes_in_word_def, word_mul_n2w, WORD_MUL_LSL])

/- HOL4: ∀xs ys a.
    word_heap a (xs ++ ys) conf = word_heap a xs conf * word_heap (a + bytes_in_word * n2w (heap_length xs)) ys conf -/
theorem word_heap_APPEND {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (xs : List (heap_element (word_loc α) (tag × List (word_loc α)))) (ys : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : word β) :
    word_heap a (APPEND xs ys) conf =
      STAR (word_heap a xs conf) (word_heap (word_add a (word_mul bytes_in_word (n2w (heap_length xs)))) ys conf) := by
  hol4 ⟨xs ys a⟩ (Induct
  \\ fs [word_heap_def, heap_length_def, SEP_CLAUSES, STAR_ASSOC]
  \\ fs [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: (∀v. P v) ⇔ ∀n. n < dimword (:α) ⇒ P (n2w n) -/
theorem FORALL_WORD {α : Type} [Nonempty α] (P : word α → Prop) :
    (∀ (v : word α), P v) = ∀ (n : Nat), n < dimword α → P (n2w n) := by replayed

/- HOL4: good_dimindex (:α) ⇒ -2w && 2w * tag = 2w * tag -/
theorem BlockNil_and_lemma {α : Type} [Nonempty α] (tag : word α) :
    good_dimindex α → word_and (word_2comp (n2w 2)) (word_mul (n2w 2) tag) = word_mul (n2w 2) tag := by replayed

/- HOL4: good_dimindex (:α) ⇒ -2w && 2w * v = 2w * v -/
theorem word_ml_inv_num_lemma {α : Type} [Nonempty α] (v : word α) :
    good_dimindex α → word_and (word_2comp (n2w 2)) (word_mul (n2w 2) v) = word_mul (n2w 2) v := by replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ws ∧ good_dimindex (:α) ∧ small_enough_int (&n) ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ((Number (&n),Word (n2w (2 * n)))::ws) -/
theorem word_ml_inv_num {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (s : state β γ) (ws : List (v × word_loc α)) (n : Nat) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s) ws ∧
        good_dimindex α ∧ small_enough_int (int_of_num n) →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s)
        ((v.Number (int_of_num n), Word (n2w (2 * n))) :: ws) := by replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ws ∧ good_dimindex (:α) ∧ small_enough_int 0 ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ((Number 0,Word 0w)::ws) -/
theorem word_ml_inv_zero {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (s : state β γ) (ws : List (v × word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s) ws ∧
        good_dimindex α ∧ small_enough_int (int_of_num 0) →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s) ((v.Number (int_of_num 0), Word (n2w 0)) :: ws) := by replayed

/- HOL4: good_dimindex (:α) ⇒ -2w && -2w * v = -2w * v -/
theorem word_ml_inv_neg_num_lemma {α : Type} [Nonempty α] (v : word α) :
    good_dimindex α → word_and (word_2comp (n2w 2)) (word_mul (word_2comp (n2w 2)) v) = word_mul (word_2comp (n2w 2)) v := by replayed

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ws ∧ good_dimindex (:α) ∧ small_enough_int (-&n) ∧ n ≠ 0 ⇒
  word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c s.refs ((Number (-&n),Word (-n2w (2 * n)))::ws) -/
theorem word_ml_inv_neg_num {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (s : state β γ) (ws : List (v × word_loc α)) (n : Nat) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s) ws ∧
        good_dimindex α ∧ small_enough_int (-int_of_num n) ∧ ¬n = 0 →
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c (state.refs s)
        ((v.Number (-int_of_num n), Word (word_2comp (n2w (2 * n)))) :: ws) := by replayed

/- HOL4: ∀xs ys a. word_list a (xs ++ ys) = word_list a xs * word_list (a + n2w (LENGTH xs) * bytes_in_word) ys -/
theorem word_list_APPEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (ys : List α) (a : word β) :
    word_list a (APPEND xs ys) =
      STAR (word_list a xs) (word_list (word_add a (word_mul (n2w (LENGTH xs)) bytes_in_word)) ys) := by
  hol4 ⟨xs ys a⟩ (Induct
  \\ fs [word_list_def, SEP_CLAUSES, STAR_ASSOC, GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB])

/- HOL4: ∀v refs stack ts. v ∈ all_vs refs stack ⇒ all_ts refs stack = all_ts refs (v::stack) -/
theorem all_ts_head_eq {α : Type} [Nonempty α] (v : dataSem.v) (refs : spt (ref dataSem.v)) (stack : List dataSem.v) (ts : α) :
    IN v (all_vs refs stack) → all_ts refs stack = all_ts refs (v :: stack) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag vals,ptr)::vars) ∧ good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w i_w x.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x + bytes_in_word + bytes_in_word * n2w index ∈ dm ∧
    memory_rel c be ts refs sp st m dm
      ((vals❲index❳,m (x + bytes_in_word + bytes_in_word * n2w index))::(Block ts' tag vals,ptr)::vars) -/
theorem memory_rel_El' {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (vals : List v) (ptr : word_loc α) (vars : List (v × word_loc α)) (index : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Block ts' tag vals, ptr) :: vars) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ (ptr_w : word α),
        ∃ (i_w : β),
          ∃ (x : word α),
            ptr = Word ptr_w ∧
              get_real_addr c st ptr_w = some x ∧
                IN (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index))) dm ∧
                  memory_rel c be ts refs sp st m dm
                    ((EL index vals, m (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index)))) ::
                      (v.Block ts' tag vals, ptr) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag vals,ptr)::(Number (&index),i)::vars) ∧ good_dimindex (:α) ∧
  index < LENGTH vals ⇒
  ∃ptr_w i_w x y.
    ptr = Word ptr_w ∧ i = Word i_w ∧ get_real_addr c st ptr_w = SOME x ∧ get_real_offset i_w = SOME y ∧ x + y ∈ dm ∧
    memory_rel c be ts refs sp st m dm ((vals❲index❳,m (x + y))::(Block ts' tag vals,ptr)::(Number (&index),i)::vars) -/
theorem memory_rel_El {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (vals : List v) (ptr : word_loc α) (index : Nat) (i : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Block ts' tag vals, ptr) :: (v.Number (int_of_num index), i) :: vars) ∧
        good_dimindex α ∧ index < LENGTH vals →
      ∃ ptr_w i_w x y,
        ptr = Word ptr_w ∧
          i = Word i_w ∧
            get_real_addr c st ptr_w = some x ∧
              get_real_offset i_w = some y ∧
                IN (word_add x y) dm ∧
                  memory_rel c be ts refs sp st m dm
                    ((EL index vals, m (word_add x y)) ::
                      (v.Block ts' tag vals, ptr) :: (v.Number (int_of_num index), i) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (x::y::z) ⇒ memory_rel c be ts refs sp st m dm (y::x::z) -/
theorem memory_rel_swap {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (x : v × word_loc α) (y : v × word_loc α) (z : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm (x :: y :: z) → memory_rel c be ts refs sp st m dm (y :: x :: z) := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ rw_ []
  \\ rw_ [])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl nn,ptr)::vars) ∧ lookup nn refs = SOME (ValueArray vals) ∧
  good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w x.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x + bytes_in_word + bytes_in_word * n2w index ∈ dm ∧
    memory_rel c be ts refs sp st m dm
      ((vals❲index❳,m (x + bytes_in_word + bytes_in_word * n2w index))::(RefPtr bl nn,ptr)::vars) -/
theorem memory_rel_Deref' {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (nn : Nat) (ptr : word_loc α) (vars : List (v × word_loc α)) (vals : List v) (index : Nat) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl nn, ptr) :: vars) ∧
        lookup nn refs = some (ValueArray vals) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ ptr_w x,
        ptr = Word ptr_w ∧
          get_real_addr c st ptr_w = some x ∧
            IN (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index))) dm ∧
              memory_rel c be ts refs sp st m dm
                ((EL index vals, m (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index)))) ::
                  (v.RefPtr bl nn, ptr) :: vars) := by replayed

/- HOL4: (∀copy_index copy_roots.
     copy_index < LENGTH copy_values ∧ memory_rel c be ts refs sp st copy_memory copy_domain (copy_root::copy_roots) ⇒
     copy_base + n2w copy_index * bytes_in_word ∈ copy_domain ∧
     memory_rel c be ts refs sp st copy_memory copy_domain
       ((copy_values❲copy_index❳,copy_memory (copy_base + n2w copy_index * bytes_in_word))::copy_root::copy_roots)) ⇒
  ∀copy_count copy_roots.
    copy_count ≤ LENGTH copy_values ∧ memory_rel c be ts refs sp st copy_memory copy_domain (copy_root::copy_roots) ⇒
    memory_rel c be ts refs sp st copy_memory copy_domain
      (eq_explode copy_base copy_memory copy_domain (TAKE copy_count copy_values) ++ copy_root::copy_roots) ∧
    eq_assum copy_base copy_memory copy_domain (TAKE copy_count copy_values) -/
theorem memory_rel_collect_fields {α : Type} [Nonempty α] (copy_values : List v) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (copy_memory : word α → word_loc α) (copy_domain : word α → Prop) (copy_root : v × word_loc α) (copy_base : word α) :
    (∀ (copy_index : Nat) (copy_roots : List (v × word_loc α)),
        copy_index < LENGTH copy_values ∧
            memory_rel c be ts refs sp st copy_memory copy_domain (copy_root :: copy_roots) →
          IN (word_add copy_base (word_mul (n2w copy_index) bytes_in_word)) copy_domain ∧
            memory_rel c be ts refs sp st copy_memory copy_domain
              ((EL copy_index copy_values, copy_memory (word_add copy_base (word_mul (n2w copy_index) bytes_in_word))) ::
                copy_root :: copy_roots)) →
      ∀ (copy_count : Nat) (copy_roots : List (v × word_loc α)),
        copy_count ≤ LENGTH copy_values ∧
            memory_rel c be ts refs sp st copy_memory copy_domain (copy_root :: copy_roots) →
          memory_rel c be ts refs sp st copy_memory copy_domain
              (APPEND (eq_explode copy_base copy_memory copy_domain (TAKE copy_count copy_values))
                (copy_root :: copy_roots)) ∧
            eq_assum copy_base copy_memory copy_domain (TAKE copy_count copy_values) := by replayed

/- HOL4: get_real_addr c st copy_pointer = SOME copy_address ∧ good_dimindex (:α) ∧
  word_copy_source refs copy_source copy_values ⇒
  ∀copy_count copy_roots.
    copy_count ≤ LENGTH copy_values ∧
    memory_rel c be ts refs sp st copy_memory copy_domain ((copy_source,Word copy_pointer)::copy_roots) ⇒
    memory_rel c be ts refs sp st copy_memory copy_domain
      (eq_explode (copy_address + bytes_in_word) copy_memory copy_domain (TAKE copy_count copy_values) ++
       (copy_source,Word copy_pointer)::copy_roots) ∧
    eq_assum (copy_address + bytes_in_word) copy_memory copy_domain (TAKE copy_count copy_values) -/
theorem memory_rel_copy_source_fields {α : Type} [Nonempty α] (c : config) (st : fmap store_name (word_loc α)) (copy_pointer : word α) (copy_address : word α) (refs : spt (ref v)) (copy_source : v) (copy_values : List v) (be : Prop) (ts : Nat) (sp : Nat) (copy_memory : word α → word_loc α) (copy_domain : word α → Prop) :
    get_real_addr c st copy_pointer = some copy_address ∧
        good_dimindex α ∧ word_copy_source refs copy_source copy_values →
      ∀ (copy_count : Nat) (copy_roots : List (v × word_loc α)),
        copy_count ≤ LENGTH copy_values ∧
            memory_rel c be ts refs sp st copy_memory copy_domain ((copy_source, Word copy_pointer) :: copy_roots) →
          memory_rel c be ts refs sp st copy_memory copy_domain
              (APPEND
                (eq_explode (word_add copy_address bytes_in_word) copy_memory copy_domain (TAKE copy_count copy_values))
                ((copy_source, Word copy_pointer) :: copy_roots)) ∧
            eq_assum (word_add copy_address bytes_in_word) copy_memory copy_domain (TAKE copy_count copy_values) := by replayed

/- HOL4: copy_offset + copy_count ≤ LENGTH copy_values ∧
  memory_rel c be ts refs sp st copy_memory copy_domain
    (eq_explode copy_base copy_memory copy_domain copy_values ++ copy_roots) ∧
  eq_assum copy_base copy_memory copy_domain copy_values ⇒
  memory_rel c be ts refs sp st copy_memory copy_domain
    (ZIP
       (TAKE copy_count (DROP copy_offset copy_values),
        GENLIST (λi. copy_memory (copy_base + n2w copy_offset * bytes_in_word + n2w i * bytes_in_word)) copy_count) ++
     copy_roots) ∧
  ∀i. i < copy_count ⇒ copy_base + n2w copy_offset * bytes_in_word + n2w i * bytes_in_word ∈ copy_domain -/
theorem memory_rel_fields_slice {α : Type} [Nonempty α] (copy_offset : Nat) (copy_count : Nat) (copy_values : List v) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (copy_memory : word α → word_loc α) (copy_domain : word α → Prop) (copy_base : word α) (copy_roots : List (v × word_loc α)) :
    copy_offset + copy_count ≤ LENGTH copy_values ∧
        memory_rel c be ts refs sp st copy_memory copy_domain
            (APPEND (eq_explode copy_base copy_memory copy_domain copy_values) copy_roots) ∧
          eq_assum copy_base copy_memory copy_domain copy_values →
      memory_rel c be ts refs sp st copy_memory copy_domain
          (APPEND
            (ZIP
              (TAKE copy_count (DROP copy_offset copy_values),
                GENLIST
                  (fun i =>
                    copy_memory
                      (word_add (word_add copy_base (word_mul (n2w copy_offset) bytes_in_word))
                        (word_mul (n2w i) bytes_in_word)))
                  copy_count))
            copy_roots) ∧
        ∀ (i : Nat),
          i < copy_count →
            IN (word_add (word_add copy_base (word_mul (n2w copy_offset) bytes_in_word)) (word_mul (n2w i) bytes_in_word))
              copy_domain := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl nn,ptr)::(Number (&index),i)::vars) ∧
  lookup nn refs = SOME (ValueArray vals) ∧ good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w i_w x y.
    ptr = Word ptr_w ∧ i = Word i_w ∧ get_real_addr c st ptr_w = SOME x ∧ get_real_offset i_w = SOME y ∧ x + y ∈ dm ∧
    memory_rel c be ts refs sp st m dm ((vals❲index❳,m (x + y))::(RefPtr bl nn,ptr)::(Number (&index),i)::vars) -/
theorem memory_rel_Deref {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (nn : Nat) (ptr : word_loc α) (index : Nat) (i : word_loc α) (vars : List (v × word_loc α)) (vals : List v) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) ∧
        lookup nn refs = some (ValueArray vals) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ ptr_w i_w x y,
        ptr = Word ptr_w ∧
          i = Word i_w ∧
            get_real_addr c st ptr_w = some x ∧
              get_real_offset i_w = some y ∧
                IN (word_add x y) dm ∧
                  memory_rel c be ts refs sp st m dm
                    ((EL index vals, m (word_add x y)) ::
                      (v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) := by replayed

/- HOL4: (LENGTH xs = 1 ⇔ ∃a1. xs = [a1]) ∧ (1 = LENGTH xs ⇔ ∃a1. xs = [a1]) -/
theorem LENGTH_EQ_1 {α : Type} [Nonempty α] (xs : List α) :
    ((LENGTH xs = 1) = ∃ a1, xs = [a1]) ∧ (1 = LENGTH xs) = ∃ a1, xs = [a1] := by
  hol4 ⟨⟩ (rw_ []
  \\ eq_tac
  \\ rw_ []
  \\ fs []
  \\ Cases_on xs
  \\ fs [LENGTH_NIL])

/- HOL4: (LENGTH xs = 2 ⇔ ∃a1 a2. xs = [a1; a2]) ∧ (2 = LENGTH xs ⇔ ∃a1 a2. xs = [a1; a2]) -/
theorem LENGTH_EQ_2 {α : Type} [Nonempty α] (xs : List α) :
    ((LENGTH xs = 2) = ∃ a1 a2, xs = [a1, a2]) ∧ (2 = LENGTH xs) = ∃ a1 a2, xs = [a1, a2] := by
  hol4 ⟨⟩ (rw_ []
  \\ eq_tac
  \\ rw_ []
  \\ fs []
  \\ Cases_on xs
  \\ fs []
  \\ Cases_on t
  \\ fs [LENGTH_NIL])

/- HOL4: (LENGTH xs = 3 ⇔ ∃a1 a2 a3. xs = [a1; a2; a3]) ∧ (3 = LENGTH xs ⇔ ∃a1 a2 a3. xs = [a1; a2; a3]) -/
theorem LENGTH_EQ_3 {α : Type} [Nonempty α] (xs : List α) :
    ((LENGTH xs = 3) = ∃ a1 a2 a3, xs = [a1, a2, a3]) ∧ (3 = LENGTH xs) = ∃ a1 a2 a3, xs = [a1, a2, a3] := by
  hol4 ⟨⟩ (rw_ []
  \\ eq_tac
  \\ rw_ []
  \\ fs []
  \\ Cases_on xs
  \\ fs []
  \\ Cases_on t
  \\ fs [LENGTH_NIL]
  \\ Cases_on t'
  \\ fs [LENGTH_NIL]
  \\ Cases_on t
  \\ fs [LENGTH_NIL])

/- HOL4: ∀xs ys a h1 h2.
    heap_split a (xs ++ ys) = SOME (h1,h2) ⇔
    if a < heap_length xs then ∃ha hb. heap_split a xs = SOME (ha,hb) ∧ h1 = ha ∧ h2 = hb ++ ys
    else ∃ha hb. heap_split (a − heap_length xs) ys = SOME (ha,hb) ∧ h1 = xs ++ ha ∧ h2 = hb -/
theorem heap_split_SOME_APPEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (ys : List (heap_element α β)) (a : Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    (heap_split a (APPEND xs ys) = some (h1, h2)) =
      if a < heap_length xs then ∃ ha hb, heap_split a xs = some (ha, hb) ∧ h1 = ha ∧ h2 = APPEND hb ys
      else ∃ ha hb, heap_split (a - heap_length xs) ys = some (ha, hb) ∧ h1 = APPEND xs ha ∧ h2 = hb := by
  hol4 ⟨xs ys a h1 h2⟩ (fs [heap_split_APPEND_if]
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ eq_tac
  \\ rw_ [])

/- HOL4: gc_kind_inv c a sp sp1 gens (ha ++ DataElement (ys1 ++ y::ys2) l (RefTag,[])::hb) ⇒
  gc_kind_inv c a sp sp1 gens (ha ++ DataElement (ys1 ++ z::ys2) l (RefTag,[])::hb) -/
theorem gc_kind_update_Ref {β α : Type} [Nonempty β] [Nonempty α] (c : config) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (ha : List (heap_element α (tag × List β))) (ys1 : List (heap_address α)) (y : heap_address α) (ys2 : List (heap_address α)) (l : Nat) (hb : List (heap_element α (tag × List β))) (z : heap_address α) :
    gc_kind_inv c a sp sp1 gens (APPEND ha (heap_element.DataElement (APPEND ys1 (y :: ys2)) l (tag.RefTag, []) :: hb)) →
      gc_kind_inv c a sp sp1 gens (APPEND ha (heap_element.DataElement (APPEND ys1 (z :: ys2)) l (tag.RefTag, []) :: hb)) := by
  unfold gc_kind_inv
  cases data_to_word.recordtype.config.seldef.gc_kind c with
  | Generational _ =>
    intro h
    refine Aux.M18PartG.replace_ref_state ?_ ?_ ha hb (by omega) h.1 h.2
    · exact Or.inl rfl
    · exact Or.inl rfl
  | _ => exact id

/- HOL4: memory_rel c be ts refs sp st m dm ((h,w)::(RefPtr bl nn,ptr)::vars) ∧ lookup nn refs = SOME (ValueArray vals) ∧
  good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w x.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x + bytes_in_word + bytes_in_word * n2w index ∈ dm ∧
    memory_rel c be ts (insert nn (ValueArray vals❲index ↦ h❳) refs) sp st
      m⦇x + bytes_in_word + bytes_in_word * n2w index ↦ w⦈ dm ((h,w)::(RefPtr bl nn,ptr)::vars) -/
theorem memory_rel_Update' {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (h : v) (w : word_loc α) (bl : Prop) (nn : Nat) (ptr : word_loc α) (vars : List (v × word_loc α)) (vals : List v) (index : Nat) :
    memory_rel c be ts refs sp st m dm ((h, w) :: (v.RefPtr bl nn, ptr) :: vars) ∧
        lookup nn refs = some (ValueArray vals) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ ptr_w x,
        ptr = Word ptr_w ∧
          get_real_addr c st ptr_w = some x ∧
            IN (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index))) dm ∧
              memory_rel c be ts (sptree.insert nn (ValueArray (LUPDATE h index vals)) refs) sp st
                (UPDATE (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index))) w m) dm
                ((h, w) :: (v.RefPtr bl nn, ptr) :: vars) := by replayed

/- HOL4: ∀copy_head copy_tail copy_prefix copy_old.
    copy_prefix < LENGTH copy_old ⇒
    TAKE (SUC copy_prefix) copy_old❲copy_prefix ↦ copy_head❳ ++ copy_tail ++ DROP (LENGTH copy_tail + SUC copy_prefix) copy_old❲copy_prefix ↦ copy_head❳ =
    TAKE copy_prefix copy_old ++ copy_head::copy_tail ++ DROP (copy_prefix + SUC (LENGTH copy_tail)) copy_old -/
theorem take_lupdate_drop_slice {α : Type} [Nonempty α] (copy_head : α) (copy_tail : List α) (copy_prefix : Nat) (copy_old : List α) :
    copy_prefix < LENGTH copy_old →
      APPEND (APPEND (TAKE (Nat.succ copy_prefix) (LUPDATE copy_head copy_prefix copy_old)) copy_tail)
          (DROP (LENGTH copy_tail + Nat.succ copy_prefix) (LUPDATE copy_head copy_prefix copy_old)) =
        APPEND (APPEND (TAKE copy_prefix copy_old) (copy_head :: copy_tail))
          (DROP (copy_prefix + Nat.succ (LENGTH copy_tail)) copy_old) := by
  hol4 ⟨copy_head copy_tail copy_prefix copy_old⟩ ((gen_tac \\ gen_tac)
  \\ Induct
  >- (Cases
   \\ simp_ [LUPDATE_def, TAKE_def, DROP_def, ADD_CLAUSES])
  \\ pop_assum assume_tac
  \\ Cases
  \\ fs [LUPDATE_def, TAKE_def, DROP_def, ADD_CLAUSES]
  \\ qmatch_goalsub_rename_tac (copy_slice_index < LENGTH copy_suffix)
  \\ last_x_assum (qspecl_then [copy_suffix] mp_tac)
  \\ fs [ADD_CLAUSES, ADD_COMM])

/- HOL4: ∀copy_values copy_words copy_offset copy_array copy_refs copy_memory copy_result copy_roots.
    lookup copy_location copy_refs = SOME (ValueArray copy_array) ∧ good_dimindex (:α) ∧
    get_real_addr c st copy_pointer = SOME copy_address ∧ LENGTH copy_values = LENGTH copy_words ∧
    copy_offset + LENGTH copy_values ≤ LENGTH copy_array ∧
    memory_rel c be ts copy_refs sp st copy_memory copy_domain
      (ZIP (copy_values,copy_words) ++ (RefPtr copy_flag copy_location,Word copy_pointer)::copy_roots) ∧
    store_list (copy_address + bytes_in_word + n2w copy_offset * bytes_in_word) copy_words copy_memory copy_domain =
    SOME copy_result ⇒
    memory_rel c be ts
      (insert copy_location
         (ValueArray (TAKE copy_offset copy_array ++ copy_values ++ DROP (copy_offset + LENGTH copy_values) copy_array))
         copy_refs) sp st copy_result copy_domain ((RefPtr copy_flag copy_location,Word copy_pointer)::copy_roots) -/
theorem memory_rel_store_array_slice {α : Type} [Nonempty α] (copy_location : Nat) (c : config) (st : fmap store_name (word_loc α)) (copy_pointer : word α) (copy_address : word α) (be : Prop) (ts : Nat) (sp : Nat) (copy_domain : word α → Prop) (copy_flag : Prop) (copy_values : List v) (copy_words : List (word_loc α)) (copy_offset : Nat) (copy_array : List v) (copy_refs : spt (ref v)) (copy_memory : word α → word_loc α) (copy_result : word α → word_loc α) (copy_roots : List (v × word_loc α)) :
    lookup copy_location copy_refs = some (ValueArray copy_array) ∧
        good_dimindex α ∧
          get_real_addr c st copy_pointer = some copy_address ∧
            LENGTH copy_values = LENGTH copy_words ∧
              copy_offset + LENGTH copy_values ≤ LENGTH copy_array ∧
                memory_rel c be ts copy_refs sp st copy_memory copy_domain
                    (APPEND (ZIP (copy_values, copy_words))
                      ((v.RefPtr copy_flag copy_location, Word copy_pointer) :: copy_roots)) ∧
                  store_list (word_add (word_add copy_address bytes_in_word) (word_mul (n2w copy_offset) bytes_in_word))
                      copy_words copy_memory copy_domain =
                    some copy_result →
      memory_rel c be ts
        (sptree.insert copy_location
          (ValueArray
            (APPEND (APPEND (TAKE copy_offset copy_array) copy_values)
              (DROP (copy_offset + LENGTH copy_values) copy_array)))
          copy_refs)
        sp st copy_result copy_domain ((v.RefPtr copy_flag copy_location, Word copy_pointer) :: copy_roots) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((h,w)::(RefPtr bl nn,ptr)::(Number (&index),i)::vars) ∧
  lookup nn refs = SOME (ValueArray vals) ∧ good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w i_w x y.
    ptr = Word ptr_w ∧ i = Word i_w ∧ get_real_addr c st ptr_w = SOME x ∧ get_real_offset i_w = SOME y ∧ x + y ∈ dm ∧
    memory_rel c be ts (insert nn (ValueArray vals❲index ↦ h❳) refs) sp st m⦇x + y ↦ w⦈ dm
      ((h,w)::(RefPtr bl nn,ptr)::(Number (&index),i)::vars) -/
theorem memory_rel_Update {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (h : v) (w : word_loc α) (bl : Prop) (nn : Nat) (ptr : word_loc α) (index : Nat) (i : word_loc α) (vars : List (v × word_loc α)) (vals : List v) :
    memory_rel c be ts refs sp st m dm ((h, w) :: (v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) ∧
        lookup nn refs = some (ValueArray vals) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ ptr_w i_w x y,
        ptr = Word ptr_w ∧
          i = Word i_w ∧
            get_real_addr c st ptr_w = some x ∧
              get_real_offset i_w = some y ∧
                IN (word_add x y) dm ∧
                  memory_rel c be ts (sptree.insert nn (ValueArray (LUPDATE h index vals)) refs) sp st
                    (UPDATE (word_add x y) w m) dm
                    ((h, w) :: (v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((h,w)::(RefPtr bl nn,ptr)::(Number (&index),i)::vars) ∧
  lookup nn refs = SOME (MutBlock tag F l cv r) ∧ good_dimindex (:α) ∧ index = LENGTH l ⇒
  ∃ptr_w i_w x y.
    ptr = Word ptr_w ∧ i = Word i_w ∧ get_real_addr c st ptr_w = SOME x ∧ get_real_offset i_w = SOME y ∧ x + y ∈ dm ∧
    memory_rel c be ts (insert nn (MutBlock tag F l h r) refs) sp st m⦇x + y ↦ w⦈ dm
      ((h,w)::(RefPtr bl nn,ptr)::(Number (&index),i)::vars) -/
theorem memory_rel_UpdateCons {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (h : v) (w : word_loc α) (bl : Prop) (nn : Nat) (ptr : word_loc α) (index : Nat) (i : word_loc α) (vars : List (v × word_loc α)) (tag : Nat) (l : List v) (cv : v) (r : List v) :
    memory_rel c be ts refs sp st m dm ((h, w) :: (v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) ∧
        lookup nn refs = some (MutBlock tag False l cv r) ∧ good_dimindex α ∧ index = LENGTH l →
      ∃ ptr_w i_w x y,
        ptr = Word ptr_w ∧
          i = Word i_w ∧
            get_real_addr c st ptr_w = some x ∧
              get_real_offset i_w = some y ∧
                IN (word_add x y) dm ∧
                  memory_rel c be ts (sptree.insert nn (MutBlock tag False l h r) refs) sp st (UPDATE (word_add x y) w m)
                    dm ((h, w) :: (v.RefPtr bl nn, ptr) :: (v.Number (int_of_num index), i) :: vars) := by replayed

/- HOL4: -1w * (bytes_in_word * w) = bytes_in_word * -w -/
theorem minus_lemma {α : Type} [Nonempty α] (w : word α) :
    word_mul (word_2comp (n2w 1)) (word_mul bytes_in_word w) = word_mul bytes_in_word (word_2comp w) := by
  change -(BitVec.ofNat (dimindex α) 1) * (bytes_in_word * w) = bytes_in_word * (-w)
  rw [BitVec.neg_mul, BitVec.one_mul, BitVec.mul_neg]

/- HOL4: n DIV 2 ** k = 0 ∧ n < dimword (:α) ⇒ n2w n ⋙ k = 0w -/
theorem n2w_lsr_eq_0 {α : Type} [Nonempty α] (n : Nat) (k : Nat) :
    n / (2 : Nat) ^ k = 0 ∧ n < dimword α → (word_lsr (n2w n) k : word α) = n2w 0 := by replayed

/- HOL4: n < 2 ** (k − m) ⇒ n < 2 ** k -/
theorem LESS_EXO_SUB (n : Nat) (k : Nat) (m : Nat) : n < 2 ^ (k - m) → n < 2 ^ k := by
  intro h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.sub_le k m))

/- HOL4: m ≤ k ⇒ n < 2 ** (k − m) ⇒ n * 2 ** m < 2 ** k -/
theorem LESS_EXO_SUB_ALT (m : Nat) (k : Nat) (n : Nat) : m ≤ k → n < 2 ^ (k - m) → n * 2 ^ m < 2 ^ k := by
  intro hmk hn
  have h := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide : 0 < 2) (n := m))
  rwa [← Nat.pow_add, Nat.sub_add_cancel hmk] at h

/- HOL4: n < 2 ** (dimindex (:α) − k) ⇒ n < dimword (:α) -/
theorem less_pow_dimindex_sub_imp {α : Type} [Nonempty α] (n : Nat) (k : Nat) :
    n < 2 ^ (dimindex α - k) → n < dimword α := by
  exact LESS_EXO_SUB n (dimindex α) k

/- HOL4: encode_header c n k = SOME w ⇒ w ≠ 0 -/
theorem encode_header_NEQ_0 (c : config) (n : Nat) (k : Nat) (w : Nat) :
    encode_header c n k = some w → ¬w = 0 := by
  hol4 ⟨⟩ (fs [encode_header_def, make_header_def])

/- HOL4: encode_header c tag len = SOME hd ∧ c.len_size + 5 < dimindex (:α) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  len < 2 ** (dimindex (:α) − 4) ∧ decode_length c (n2w hd) = n2w len -/
theorem encode_header_IMP {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) (hd : Nat) :
    encode_header c tag len = some hd ∧
        data_to_word.recordtype.config.seldef.len_size c + (5 : Nat) < dimindex α ∧
          good_dimindex α ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      len < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧ (decode_length c (n2w hd) : word α) = n2w len := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((h,w)::(RefPtr F nn,ptr)::vars) ∧ lookup nn refs = SOME (Thunk NotEvaluated v) ∧
  good_dimindex (:α) ⇒
  ∃ptr_w x.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x + bytes_in_word ∈ dm ∧
    memory_rel c be ts (insert nn (Thunk NotEvaluated h) refs) sp st m⦇x + bytes_in_word ↦ w⦈ dm
      ((h,w)::(RefPtr F nn,ptr)::vars) -/
theorem memory_rel_UpdateThunk_NotEvaluated {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (h : v) (w : word_loc α) (nn : Nat) (ptr : word_loc α) (vars : List (v × word_loc α)) (v : dataSem.v) :
    memory_rel c be ts refs sp st m dm ((h, w) :: (dataSem.v.RefPtr False nn, ptr) :: vars) ∧
        lookup nn refs = some (bvlSem.Thunk NotEvaluated v) ∧ good_dimindex α →
      ∃ ptr_w x,
        ptr = Word ptr_w ∧
          get_real_addr c st ptr_w = some x ∧
            IN (word_add x bytes_in_word) dm ∧
              memory_rel c be ts (sptree.insert nn (bvlSem.Thunk NotEvaluated h) refs) sp st
                (UPDATE (word_add x bytes_in_word) w m) dm ((h, w) :: (dataSem.v.RefPtr False nn, ptr) :: vars) := by replayed

/- HOL4: thunk_tag_to_bits Evaluated ≪ 3 ‖ 6w = 14w -/
theorem thunk_tag_bits_lemma {α : Type} [Nonempty α] :
    (word_or (word_lsl (thunk_tag_to_bits Evaluated) 3) (n2w 6) : word α) = n2w 14 := by
  change ((BitVec.ofNat (dimindex α) 1 <<< 3) ||| BitVec.ofNat (dimindex α) 6) = _
  have shift : BitVec.ofNat (dimindex α) 1 <<< 3 = BitVec.ofNat (dimindex α) 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [shift, ← BitVec.ofNat_or]
  rfl

/- HOL4: memory_rel c be ts refs sp st m dm ((h,w)::(RefPtr F nn,ptr)::vars) ∧ lookup nn refs = SOME (Thunk NotEvaluated v) ∧
  encode_header c (8 + 6) 1 = SOME hdr ∧ dest_thunk h refs = NotThunk ∧ good_dimindex (:α) ⇒
  ∃ptr_w x.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x ∈ dm ∧ x + bytes_in_word ∈ dm ∧
    memory_rel c be ts (insert nn (Thunk Evaluated h) refs) sp st (m =++ [(x,Word (n2w hdr)); (x + bytes_in_word,w)]) dm
      ((h,w)::(RefPtr F nn,ptr)::vars) -/
theorem memory_rel_UpdateThunk_Evaluated {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (h : v) (w : word_loc α) (nn : Nat) (ptr : word_loc α) (vars : List (v × word_loc α)) (v : dataSem.v) (hdr : Nat) :
    memory_rel c be ts refs sp st m dm ((h, w) :: (dataSem.v.RefPtr False nn, ptr) :: vars) ∧
        lookup nn refs = some (bvlSem.Thunk NotEvaluated v) ∧
          encode_header c (8 + 6) 1 = some hdr ∧ dest_thunk h refs = dest_thunk_ret.NotThunk ∧ good_dimindex α →
      ∃ ptr_w x,
        ptr = Word ptr_w ∧
          get_real_addr c st ptr_w = some x ∧
            IN x dm ∧
              IN (word_add x bytes_in_word) dm ∧
                memory_rel c be ts (sptree.insert nn (bvlSem.Thunk Evaluated h) refs) sp st
                  (UPDATE_LIST m [(x, Word (n2w hdr)), (word_add x bytes_in_word, w)]) dm
                  ((h, w) :: (dataSem.v.RefPtr False nn, ptr) :: vars) := by replayed

/- HOL4: word_list_exists a 0 = emp ∧
  word_list_exists a (SUC n) = SEP_EXISTS w. one (a,w) * word_list_exists (a + bytes_in_word) n -/
theorem word_list_exists_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : word α) (n : Nat) :
    (word_list_exists a 0 : HOL.set (HOL.set (word α × β))) = emp ∧
      (word_list_exists a (Nat.succ n) : HOL.set (HOL.set (word α × γ))) =
        SEP_EXISTS fun w => STAR (one (a, w)) (word_list_exists (word_add a bytes_in_word) n) := by replayed

/- HOL4: good_dimindex (:α) ⇒ byte_aligned bytes_in_word -/
theorem byte_aligned_bytes_in_word {α : Type} [Nonempty α] :
    good_dimindex α → byte_aligned (bytes_in_word : word α) := by replayed

/- HOL4: ∀n a h.
    good_dimindex (:α) ∧ byte_aligned a ∧ word_list_exists a n h ⇒
    FINITE h ∧ CARD h = n ∧ ∀p v. (p,v) ∈ h ⇒ byte_aligned p -/
theorem word_list_exists_size {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (a : word α) (h : word α × β → Prop) :
    good_dimindex α ∧ byte_aligned a ∧ word_list_exists a n h →
      FINITE h ∧ CARD h = n ∧ ∀ (p : word α) (v : β), IN (p, v) h → byte_aligned p := by replayed

/- HOL4: good_dimindex (:α) ∧ h ⊆ fun2set (m,dm) ∧ (∀p v. (p,v) ∈ h ⇒ byte_aligned p) ⇒
  CARD h ≤ dimword (:α) DIV (dimindex (:α) DIV 8) -/
theorem aligned_fun2set_card_bound {α β : Type} [Nonempty α] [Nonempty β] (h : word α × β → Prop) (m : word α → β) (dm : word α → Prop) :
    (good_dimindex α ∧ SUBSET h (fun2set (m, dm)) ∧ ∀ (p : word α) (v : β), IN (p, v) h → byte_aligned p) →
      CARD h ≤ dimword α / (dimindex α / 8) := by replayed

/- HOL4: ∀m n a. word_list_exists a (m + n) = word_list_exists a m * word_list_exists (a + bytes_in_word * n2w m) n -/
theorem word_list_exists_ADD {α β : Type} [Nonempty α] [Nonempty β] (m : Nat) (n : Nat) (a : word α) :
    (word_list_exists a (m + n) : HOL.set (HOL.set (word α × β))) =
      STAR (word_list_exists a m) (word_list_exists (word_add a (word_mul bytes_in_word (n2w m))) n) := by replayed

/- HOL4: ∀xs a frame m dm.
    (word_list_exists a (LENGTH xs) * frame) (fun2set (m,dm)) ⇒
    ∃m1. store_list a xs m dm = SOME m1 ∧ (word_list a xs * frame) (fun2set (m1,dm)) -/
theorem store_list_thm {α : Type} [Nonempty α] (xs : List (word_loc α)) (a : word α) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) :
    STAR (word_list_exists a (LENGTH xs)) frame (fun2set (m, dm)) →
      ∃ m1, store_list a xs m dm = some m1 ∧ STAR (word_list a xs) frame (fun2set (m1, dm)) := by replayed

/- HOL4: word_payload addrs ll tags tt1 conf = (h,ts,T) ⇒ LENGTH ts = ll -/
theorem word_payload_IMP {α β : Type} [Nonempty α] [Nonempty β] (addrs : List (heap_address (word_loc β))) (ll : Nat) (tags : tag) (tt1 : List (word_loc β)) (conf : config) (h : word α) (ts : List (word_loc β)) :
    word_payload addrs ll tags tt1 conf = (h, ts, True) → LENGTH ts = ll := by
  hol4 ⟨⟩ (Cases_on tags
  \\ fs [word_payload_def]
  \\ rw_ []
  \\ fs [])

/- HOL4: ∀temp p curr. (p * word_el curr temp conf) s ⇒ (p * word_list_exists curr (el_length temp)) s -/
theorem word_el_IMP_word_list_exists {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (s : word β × word_loc α → Prop) (temp : heap_element (word_loc α) (tag × List (word_loc α))) (p : (word β × word_loc α → Prop) → Prop) (curr : word β) :
    STAR p (word_el curr temp conf) s → STAR p (word_list_exists curr (el_length temp)) s := by replayed

/- HOL4: ∀temp p curr. (p * word_heap curr temp conf) s ⇒ (p * word_list_exists curr (heap_length temp)) s -/
theorem word_heap_IMP_word_list_exists {α β : Type} [Nonempty α] [Nonempty β] (conf : config) (s : word β × word_loc α → Prop) (temp : List (heap_element (word_loc α) (tag × List (word_loc α)))) (p : (word β × word_loc α → Prop) → Prop) (curr : word β) :
    STAR p (word_heap curr temp conf) s → STAR p (word_list_exists curr (heap_length temp)) s := by replayed

/- HOL4: good_dimindex (:α) ∧ heap_in_memory_store heap a sp sp1 gens c st m dm limit ⇒
  heap_length heap + limit ≤ dimword (:α) DIV (dimindex (:α) DIV 8) -/
theorem heap_in_memory_store_bound {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (c : config) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (limit : Nat) :
    good_dimindex α ∧ heap_in_memory_store heap a sp sp1 gens c st m dm limit →
      heap_length heap + limit ≤ dimword α / (dimindex α / 8) := by replayed

/- HOL4: ∀rs ws f. LIST_REL (λv w. f v = w) rs ws ⇔ MAP f rs = ws -/
theorem EVERY2_f_EQ {β α : Type} [Nonempty β] [Nonempty α] (rs : List α) (ws : List β) (f : α → β) :
    LIST_REL (fun v w => f v = w) rs ws = (MAP f rs = ws) := by replayed

/- HOL4: word_heap a (heap_expand n) conf = word_list_exists a n -/
theorem word_heap_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (a : word α) (n : Nat) (conf : config) :
    (word_heap a (heap_expand n) conf : (word α × word_loc β → Prop) → Prop) = word_list_exists a n := by
  hol4 ⟨⟩ (Cases_on n
  \\ fs [heap_expand_def]
  \\ fs [word_heap_def, word_list_exists_def, LENGTH_NIL, FUN_EQ_THM, SEP_EXISTS_THM, cond_STAR, word_list_def, word_el_def, SEP_CLAUSES])

/- HOL4: get_lowerbits c v = get_lowerbits c v ‖ 1w -/
theorem get_lowerbits_or_1 {α : Type} [Nonempty α] (c : config) (v : word_loc α) :
    get_lowerbits c v = word_or (get_lowerbits c v) (n2w 1) := by
  cases v <;> simp [get_lowerbits, word_or, BitVec.or_assoc, BitVec.or_self]

/- HOL4: memory_rel c be ts refs sp st m dm (vs ++ vars) ∧ good_dimindex (:α) ∧
  Word64Rep (:α) w64 = DataElement [] (LENGTH ws) (Word64Tag,ws) ∧ LENGTH ws < sp ∧
  encode_header c word64_tag (LENGTH ws) = SOME hd ⇒
  ∃ne curr m1.
    FLOOKUP st NextFree = SOME (Word ne) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    store_list ne (Word (n2w hd)::ws) m dm = SOME m1 ∧
    memory_rel c be ts refs (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word (ne + bytes_in_word * n2w (LENGTH ws + 1))⟩ m1 dm
      ((Word64 w64,make_ptr c (ne − curr) 0w (LENGTH ws))::vars) -/
theorem memory_rel_Word64_alt {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List (v × word_loc α)) (vars : List (v × word_loc α)) (w64 : word (Fin 64)) (ws : List (word_loc α)) (hd : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND vs vars) ∧
        good_dimindex α ∧
          (Word64Rep α w64 : heap_element (word_loc α) (tag × List (word_loc α))) =
              heap_element.DataElement [] (LENGTH ws) (tag.Word64Tag, ws) ∧
            LENGTH ws < sp ∧ encode_header c word64_tag (LENGTH ws) = some hd →
      ∃ ne curr m1,
        FLOOKUP st NextFree = some (Word ne) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            store_list ne (Word (n2w hd) :: ws) m dm = some m1 ∧
              memory_rel c be ts refs (sp - (LENGTH ws + (1 : Nat)))
                (FUPDATE st (NextFree, Word (word_add ne (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))))))) m1 dm
                ((v.Word64 w64, make_ptr c (word_sub ne curr) (n2w 0 : word α) (LENGTH ws)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (w1::w2::vars) ∧ good_dimindex (:α) ∧
  Word64Rep (:α) w64 = DataElement [] (LENGTH ws) (Word64Tag,ws) ∧ LENGTH ws < sp ∧
  encode_header c word64_tag (LENGTH ws) = SOME hd ⇒
  ∃ne curr m1.
    FLOOKUP st NextFree = SOME (Word ne) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    store_list ne (Word (n2w hd)::ws) m dm = SOME m1 ∧
    memory_rel c be ts refs (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word (ne + bytes_in_word * n2w (LENGTH ws + 1))⟩ m1 dm
      ((Word64 w64,make_ptr c (ne − curr) 0w (LENGTH ws))::vars) -/
theorem memory_rel_WordOp64_alt {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (w1 : v × word_loc α) (w2 : v × word_loc α) (vars : List (v × word_loc α)) (w64 : word (Fin 64)) (ws : List (word_loc α)) (hd : Nat) :
    memory_rel c be ts refs sp st m dm (w1 :: w2 :: vars) ∧
        good_dimindex α ∧
          (Word64Rep α w64 : heap_element (word_loc α) (tag × List (word_loc α))) =
              heap_element.DataElement [] (LENGTH ws) (tag.Word64Tag, ws) ∧
            LENGTH ws < sp ∧ encode_header c word64_tag (LENGTH ws) = some hd →
      ∃ ne curr m1,
        FLOOKUP st NextFree = some (Word ne) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            store_list ne (Word (n2w hd) :: ws) m dm = some m1 ∧
              memory_rel c be ts refs (sp - (LENGTH ws + (1 : Nat)))
                (FUPDATE st (NextFree, Word (word_add ne (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))))))) m1 dm
                ((v.Word64 w64, make_ptr c (word_sub ne curr) (n2w 0 : word α) (LENGTH ws)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (vs ++ vars) ∧ good_dimindex (:α) ∧ ¬small_int (dimindex (:α)) i ∧
  Bignum i = DataElement [] (LENGTH ws) (NumTag is_neg,MAP Word ws) ∧ LENGTH ws < sp ∧ encode_header c (w2n (b2w is_neg ≪ 2 ‖ 3w)) (LENGTH ws) = SOME hd ⇒
  ∃next curr m1.
    FLOOKUP st NextFree = SOME (Word next) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧ store_list next (Word (n2w hd)::MAP Word ws) m dm = SOME m1 ∧
    memory_rel c be ts refs (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word (next + bytes_in_word * n2w (LENGTH ws + 1))⟩ m1 dm
      ((Number i,make_ptr c (next − curr) 0w (LENGTH ws))::vars) -/
theorem IMP_memory_rel_bignum_alt {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List (v × word_loc α)) (vars : List (v × word_loc α)) (i : Int) (ws : List (word α)) (is_neg : Prop) (hd : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND vs vars) ∧
        good_dimindex α ∧
          ¬small_int (dimindex α) i ∧
            (Bignum i : heap_element (word_loc α) (tag × List (word_loc α))) =
                heap_element.DataElement [] (LENGTH ws) (tag.NumTag is_neg, MAP Word ws) ∧
              LENGTH ws < sp ∧
                encode_header c (w2n (word_or (word_lsl (b2w is_neg) 2) (n2w 3) : word α)) (LENGTH ws) = some hd →
      ∃ next curr m1,
        FLOOKUP st NextFree = some (Word next) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            store_list next (Word (n2w hd) :: MAP Word ws) m dm = some m1 ∧
              memory_rel c be ts refs (sp - (LENGTH ws + (1 : Nat)))
                (FUPDATE st (NextFree, Word (word_add next (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))))))) m1 dm
                ((v.Number i, make_ptr c (word_sub next curr) (n2w 0 : word α) (LENGTH ws)) :: vars) := by
  rintro ⟨⟨heap,limit,a,space,sp1,gens,hm,hw,hlimit,hspace⟩,good,hbig,hnum,less,hh⟩
  rw [word_ml_inv] at hw
  obtain ⟨hs,ha,hr⟩ := hw
  obtain ⟨rs,roots,rfl,hlen,hroots⟩ :=
    Aux.M18PartL.split_roots (word_addr c) Prod.snd vs vars hs hr
  have hfit : LENGTH ws < space := Nat.lt_of_lt_of_le less hspace
  rw [show MAP Prod.fst (APPEND vs vars) =
      APPEND (MAP Prod.fst vs) (MAP Prod.fst vars) from List.map_append] at ha
  obtain ⟨heap',hstore,ha'⟩ := bignum_alt_thm c (MAP Prod.fst vs) (MAP Prod.fst vars) refs
    rs roots heap be a space sp1 gens limit ts i (LENGTH ws) (tag.NumTag is_neg) (MAP Word ws)
    ⟨ha, (List.length_map _).trans hlen, hbig, hnum, by simpa [LENGTH,MAP] using hfit⟩
  rw [hnum] at hstore
  rw [Aux.M18PartL.tag_value good] at hh
  obtain ⟨next,curr,m1,hn,hc,hwrite,hptr,hm'⟩ :=
    Aux.M18PartL.allocate c a space sp1 limit gens heap heap' st m dm ws is_neg hd
      good hfit hm hstore hh
      (fun hlen hwidth => encode_header_IMP c _ _ hd ⟨hh,hlen,good,hwidth⟩)
      word_list_exists_ADD (fun xs w frame => store_list_thm xs w frame m dm)
  refine ⟨next,curr,m1,hn,hc,hwrite,heap',limit,a + LENGTH ws + 1,space - LENGTH ws - 1,
    sp1,gens,hm',?_,hlimit,by omega⟩
  rw [word_ml_inv]
  exact ⟨heap_address.Pointer a (Word (n2w 0)) :: roots,ha',hptr,hroots⟩

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ good_dimindex (:α) ∧ ¬small_int (dimindex (:α)) i ∧
  Bignum i = DataElement [] (LENGTH ws) (NumTag is_neg,MAP Word ws) ∧ LENGTH ws < sp ∧
  encode_header c (w2n (b2w is_neg ≪ 2 ‖ 3w)) (LENGTH ws) = SOME hd ⇒
  ∃next curr m1.
    FLOOKUP st NextFree = SOME (Word next) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    store_list next (Word (n2w hd)::MAP Word ws) m dm = SOME m1 ∧
    memory_rel c be ts refs (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word (next + bytes_in_word * n2w (LENGTH ws + 1))⟩ m1
      dm ((Number i,make_ptr c (next − curr) 0w (LENGTH ws))::vars) -/
theorem IMP_memory_rel_bignum_alt_2 {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (i : Int) (ws : List (word α)) (is_neg : Prop) (hd : Nat) :
    memory_rel c be ts refs sp st m dm vars ∧
        good_dimindex α ∧
          ¬small_int (dimindex α) i ∧
            (Bignum i : heap_element (word_loc α) (tag × List (word_loc α))) =
                heap_element.DataElement [] (LENGTH ws) (tag.NumTag is_neg, MAP Word ws) ∧
              LENGTH ws < sp ∧
                encode_header c (w2n (word_or (word_lsl (b2w is_neg) 2) (n2w 3) : word α)) (LENGTH ws) = some hd →
      ∃ next curr m1,
        FLOOKUP st NextFree = some (Word next) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            store_list next (Word (n2w hd) :: MAP Word ws) m dm = some m1 ∧
              memory_rel c be ts refs (sp - (LENGTH ws + (1 : Nat)))
                (FUPDATE st (NextFree, Word (word_add next (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))))))) m1 dm
                ((v.Number i, make_ptr c (word_sub next curr) (n2w 0 : word α) (LENGTH ws)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (ZIP (vals,ws) ++ vars) ∧ LENGTH vals = LENGTH ws ∧ (vals = [] ⇒ is_exn_tag tag) ∧
  encode_header c (4 * tag) (LENGTH ws) = SOME hd ∧ LENGTH ws < sp ∧ good_dimindex (:α) ⇒
  ∃free curr m1.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w = free + bytes_in_word * n2w (LENGTH ws + 1)
     in
       store_list free (Word (n2w hd)::ws) m dm = SOME m1 ∧
       memory_rel c be (if vals = [] then ts else (ts + 1)) refs (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word w⟩ m1 dm
         ((Block (if vals = [] then 0 else ts) tag vals,make_cons_ptr c (free − curr) tag (LENGTH ws))::vars)) -/
theorem memory_rel_Cons1 {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vals : List v) (ws : List (word_loc α)) (vars : List (v × word_loc α)) (tag : Nat) (hd : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND (ZIP (vals, ws)) vars) ∧
        LENGTH vals = LENGTH ws ∧
          (vals = [] → is_exn_tag tag) ∧
            encode_header c (4 * tag) (LENGTH ws) = some hd ∧ LENGTH ws < sp ∧ good_dimindex α →
      ∃ free curr m1,
        FLOOKUP st NextFree = some (Word free) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            let w := word_add free (word_mul bytes_in_word (n2w (LENGTH ws + 1)));
            store_list free (Word (n2w hd) :: ws) m dm = some m1 ∧
              memory_rel c be (if vals = [] then ts else ts + 1) refs (sp - (LENGTH ws + 1))
                (FUPDATE st (NextFree, Word w)) m1 dm
                ((v.Block (if vals = [] then 0 else ts) tag vals, make_cons_ptr c (word_sub free curr) tag (LENGTH ws)) ::
                  vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (ZIP (vals,ws) ++ vars) ∧ LENGTH vals = LENGTH ws ∧ vals ≠ [] ∧
  encode_header c (4 * tag) (LENGTH ws) = SOME hd ∧ LENGTH ws < sp ∧ good_dimindex (:α) ∧ index < LENGTH vals ∧
  ptr ∉ domain refs ∧ (∀gs. c.gc_kind ≠ Generational gs) ⇒
  ∃free curr m1.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w = free + bytes_in_word * n2w (LENGTH ws + 1)
     in
       store_list free (Word (n2w hd)::ws) m dm = SOME m1 ∧
       memory_rel c be ts (insert ptr (MutBlock tag F (TAKE index vals) vals❲index❳ (DROP (index + 1) vals)) refs)
         (sp − (LENGTH ws + 1)) st⟨NextFree ↦ Word w⟩ m1 dm
         ((RefPtr F ptr,make_cons_ptr c (free − curr) tag (LENGTH ws))::vars)) -/
theorem memory_rel_MutCons {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vals : List v) (ws : List (word_loc α)) (vars : List (v × word_loc α)) (tag : Nat) (hd : Nat) (index : Nat) (ptr : Nat) :
    (memory_rel c be ts refs sp st m dm (APPEND (ZIP (vals, ws)) vars) ∧
        LENGTH vals = LENGTH ws ∧
          ¬vals = [] ∧
            encode_header c (4 * tag) (LENGTH ws) = some hd ∧
              LENGTH ws < sp ∧
                good_dimindex α ∧
                  index < LENGTH vals ∧
                    ¬IN ptr (domain refs) ∧
                      ∀ (gs : List Nat), ¬data_to_word.recordtype.config.seldef.gc_kind c = Generational gs) →
      ∃ free curr m1,
        FLOOKUP st NextFree = some (Word free) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            let w := word_add free (word_mul bytes_in_word (n2w (LENGTH ws + 1)));
            store_list free (Word (n2w hd) :: ws) m dm = some m1 ∧
              memory_rel c be ts
                (sptree.insert ptr (MutBlock tag False (TAKE index vals) (EL index vals) (DROP (index + 1) vals)) refs)
                (sp - (LENGTH ws + 1)) (FUPDATE st (NextFree, Word w)) m1 dm
                ((v.RefPtr False ptr, make_cons_ptr c (word_sub free curr) tag (LENGTH ws)) :: vars) := by replayed

/- HOL4: INJ (FAPPLY tf) (FDOM tf) s ∧ ts2 ∉ FDOM tf ∧ x ∉ FRANGE tf ∧ x ∈ s ⇒ INJ (FAPPLY tf⟨ts2 ↦ x⟩) (FDOM tf⟨ts2 ↦ x⟩) s -/
theorem INJ_FUPDATE {α β : Type} [Nonempty α] [Nonempty β] (tf : fmap α β) (s : β → Prop) (ts2 : α) (x : β) :
    INJ (FAPPLY tf) (FDOM tf) s ∧ ¬IN ts2 (FDOM tf) ∧ ¬IN x (FRANGE tf) ∧ IN x s →
      INJ (FAPPLY (FUPDATE tf (ts2, x))) (FDOM (FUPDATE tf (ts2, x))) s := by
  hol4 ⟨⟩ (gvs [INJ_DEF, FRANGE_DEF, FAPPLY_FUPDATE_THM]
  \\ metis_tac [])

/- HOL4: ∀v refs ts_opt v' refs' ts'. finalise_cons v refs ts_opt = SOME (v',refs',ts') ∧ lookup ptr refs = NONE ⇒ lookup ptr refs' = NONE -/
theorem finalise_cons_none (ptr : Nat) (v : dataSem.v) (refs : spt (ref dataSem.v)) (ts_opt : Option Nat) (v' : dataSem.v) (refs' : spt (ref dataSem.v)) (ts' : Option Nat) :
    finalise_cons v refs ts_opt = some (v', refs', ts') ∧ lookup ptr refs = none → lookup ptr refs' = none := by replayed

/- HOL4: ∀c v refs1 x f tf heap refs.
    v_inv c v refs1 (x,f,tf,heap) ∧ (∀n. lookup n refs = lookup n refs1) ⇒ v_inv c v refs (x,f,tf,heap) -/
theorem v_inv_swap_refs {α : Type} [Nonempty α] (c : config) (v : dataSem.v) (refs1 : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (refs : spt (ref dataSem.v)) :
    (v_inv c v refs1 (x, f, tf, heap) ∧ ∀ (n : Nat), lookup n refs = lookup n refs1) → v_inv c v refs (x, f, tf, heap) := by replayed

/- HOL4: bc_stack_ref_inv c ts vars refs (xs,heap,be) ∧ (∀n. lookup n refs = lookup n refs1) ⇒
  bc_stack_ref_inv c ts vars refs1 (xs,heap,be) -/
theorem bc_stack_ref_inv_swap_refs {α : Type} [Nonempty α] (c : config) (ts : Nat) (vars : List v) (refs : spt (ref v)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (refs1 : spt (ref v)) :
    (bc_stack_ref_inv c ts vars refs (xs, heap, be) ∧ ∀ (n : Nat), lookup n refs = lookup n refs1) →
      bc_stack_ref_inv c ts vars refs1 (xs, heap, be) := by replayed

/- HOL4: blocks_unique ts vs2 ∧ vs1 ⊆ vs2 ⇒ blocks_unique ts vs1 -/
theorem blocks_unique_SUBSET (ts : Nat) (vs2 : v → Prop) (vs1 : v → Prop) :
    blocks_unique ts vs2 ∧ SUBSET vs1 vs2 → blocks_unique ts vs1 := by
  hol4 ⟨⟩ (rw_ [blocks_unique_def, SUBSET_DEF]
  \\ metis_tac [])

/- HOL4: blocks_unique ts vs ⇒ blocks_unique (SUC ts) (Block ts tag l INSERT vs) -/
theorem blocks_unique_INSERT (ts : Nat) (vs : v → Prop) (tag : Nat) (l : List v) :
    blocks_unique ts vs → blocks_unique (Nat.succ ts) (INSERT (v.Block ts tag l) vs) := by
  hol4 ⟨⟩ (rw_ [blocks_unique_def]
  \\ gvs []
  \\ metis_tac [prim_rec.LESS_REFL, prim_rec.LESS_SUC])

/- HOL4: all_ts refs stack ⊆ all_ts refs (x::stack) -/
theorem all_ts_CONS_SUBSET (refs : spt (ref v)) (stack : List v) (x : v) :
    SUBSET (all_ts refs stack) (all_ts refs (x :: stack)) := by
  hol4 ⟨⟩ (irule all_ts_SUBSET_gen
  \\ rw_ []
  \\ metis_tac [])

/- HOL4: MEM v (v_all_vs stack) ⇒ v ∈ all_vs refs stack -/
theorem in_all_vs_stack (v : dataSem.v) (stack : List dataSem.v) (refs : spt (ref dataSem.v)) :
    MEM v (v_all_vs stack) → IN v (all_vs refs stack) := by
  hol4 ⟨⟩ (rw_ [all_vs_def])

/- HOL4: lookup n refs = SOME (MutBlock tg fin l c r) ∧ MEM v (v_all_vs (l ++ [c] ++ r)) ⇒ v ∈ all_vs refs stack -/
theorem in_all_vs_MutBlock (n : Nat) (refs : spt (ref v)) (tg : Nat) (fin : Prop) (l : List v) (c : v) (r : List v) (v : dataSem.v) (stack : List dataSem.v) :
    lookup n refs = some (MutBlock tg fin l c r) ∧ MEM v (v_all_vs (APPEND (APPEND l [c]) r)) →
      IN v (all_vs refs stack) := by
  hol4 ⟨⟩ (rw_ [all_vs_def, v_all_vs_append]
  \\ disj1_tac
  \\ disj2_tac
  \\ qexistsl_tac [n, tg, fin, l, c, r]
  \\ gvs [])

/- HOL4: x ∈ all_vs refs stack ⇒ all_vs refs (x::stack) ⊆ all_vs refs stack -/
theorem all_vs_CONS_SUBSET (x : v) (refs : spt (ref v)) (stack : List v) :
    IN x (all_vs refs stack) → SUBSET (all_vs refs (x :: stack)) (all_vs refs stack) := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tag fin left cen right) ⇒ all_vs refs (cen::stack) ⊆ all_vs refs stack -/
theorem all_vs_MutBlock_centre (ptr : Nat) (refs : spt (ref v)) (tag : Nat) (fin : Prop) (left : List v) (cen : v) (right : List v) (stack : List v) :
    lookup ptr refs = some (MutBlock tag fin left cen right) → SUBSET (all_vs refs (cen :: stack)) (all_vs refs stack) := by
  hol4 ⟨⟩ (strip_tac
  \\ irule all_vs_CONS_SUBSET
  \\ irule in_all_vs_MutBlock
  \\ first_x_assum irule_at
  \\ irule MEM_v_all_vs
  \\ simp_ [])

/- HOL4: lookup ptr refs = SOME (MutBlock tag F left cen right) ⇒
  all_vs (insert ptr (MutBlock tag T left cen right) refs) (Block ts2 tag (left ++ [res] ++ right)::vars) ⊆
  Block ts2 tag (left ++ [res] ++ right) INSERT all_vs refs (res::RefPtr b ptr::vars) -/
theorem all_vs_MutBlock_T (ptr : Nat) (refs : spt (ref v)) (tag : Nat) (left : List v) (cen : v) (right : List v) (ts2 : Nat) (res : v) (vars : List v) (b : Prop) :
    lookup ptr refs = some (MutBlock tag False left cen right) →
      SUBSET
        (all_vs (sptree.insert ptr (MutBlock tag True left cen right) refs)
          (v.Block ts2 tag (APPEND (APPEND left [res]) right) :: vars))
        (INSERT (v.Block ts2 tag (APPEND (APPEND left [res]) right)) (all_vs refs (res :: v.RefPtr b ptr :: vars))) := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tag fin left cen right) ∧ reachable_refs (cen::RefPtr b ptr::vars) refs n ⇒ reachable_refs (RefPtr b ptr::vars) refs n -/
theorem reachable_refs_MutBlock_centre (ptr : Nat) (refs : spt (ref v)) (tag : Nat) (fin : Prop) (left : List v) (cen : v) (right : List v) (b : Prop) (vars : List v) (n : Nat) :
    lookup ptr refs = some (MutBlock tag fin left cen right) ∧ reachable_refs (cen :: v.RefPtr b ptr :: vars) refs n →
      reachable_refs (v.RefPtr b ptr :: vars) refs n := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tg fin1 l c r) ⇒ ref_edge (insert ptr (MutBlock tg fin2 l c r) refs) = ref_edge refs -/
theorem ref_edge_insert_MutBlock (ptr : Nat) (refs : spt (ref v)) (tg : Nat) (fin1 : Prop) (l : List v) (c : v) (r : List v) (fin2 : Prop) :
    lookup ptr refs = some (MutBlock tg fin1 l c r) →
      ref_edge (sptree.insert ptr (MutBlock tg fin2 l c r) refs) = ref_edge refs := by
  hol4 ⟨⟩ (rw_ [FUN_EQ_THM, ref_edge_MutBlock]
  \\ rw_ []
  \\ gvs [ref_edge_def])

/- HOL4: lookup ptr refs = SOME (MutBlock tag F left cen right) ∧
  reachable_refs (Block ts2 tag (left ++ [res] ++ right)::vars) (insert ptr (MutBlock tag T left cen right) refs) n ⇒
  reachable_refs (res::RefPtr b ptr::vars) refs n -/
theorem reachable_refs_MutBlock_T (ptr : Nat) (refs : spt (ref v)) (tag : Nat) (left : List v) (cen : v) (right : List v) (ts2 : Nat) (res : v) (vars : List v) (n : Nat) (b : Prop) :
    lookup ptr refs = some (MutBlock tag False left cen right) ∧
        reachable_refs (v.Block ts2 tag (APPEND (APPEND left [res]) right) :: vars)
          (sptree.insert ptr (MutBlock tag True left cen right) refs) n →
      reachable_refs (res :: v.RefPtr b ptr :: vars) refs n := by replayed

/- HOL4: lookup ptr refs = SOME (MutBlock tg fin1 l c r) ⇒ dest_thunk v (insert ptr (MutBlock tg fin2 l c r) refs) = dest_thunk v refs -/
theorem dest_thunk_insert_MutBlock (ptr : Nat) (refs : spt (ref v)) (tg : Nat) (fin1 : Prop) (l : List v) (c : v) (r : List v) (v : dataSem.v) (fin2 : Prop) :
    lookup ptr refs = some (MutBlock tg fin1 l c r) →
      dest_thunk v (sptree.insert ptr (MutBlock tg fin2 l c r) refs) = dest_thunk v refs := by
  hol4 ⟨⟩ (rw_ [oneline dest_thunk_def]
  \\ every_case_tac
  \\ gvs [lookup_insert, AllCaseEqs])

/- HOL4: bc_stack_ref_inv c ts (RefPtr b ptr::vars) refs (x::xs,heap,be) ∧
  lookup ptr refs = SOME (MutBlock tag F left cen right) ⇒
  ∃ptr_n zs.
    x = Pointer ptr_n (ref_ptr_annot c (lookup ptr refs)) ∧ heap_lookup ptr_n heap = SOME (BlockRep tag zs) ∧
    LENGTH zs = LENGTH left + 1 + LENGTH right ∧
    bc_stack_ref_inv c ts (cen::RefPtr b ptr::vars) refs (zs❲LENGTH left❳::x::xs,heap,be) -/
theorem bc_stack_ref_inv_MutBlock_centre {α : Type} [Nonempty α] (c : config) (ts : Nat) (b : Prop) (ptr : Nat) (vars : List v) (refs : spt (ref v)) (x : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (tag : Nat) (left : List v) (cen : v) (right : List v) :
    bc_stack_ref_inv c ts (v.RefPtr b ptr :: vars) refs (x :: xs, heap, be) ∧
        lookup ptr refs = some (MutBlock tag False left cen right) →
      ∃ ptr_n zs,
        x = heap_address.Pointer ptr_n (ref_ptr_annot c (lookup ptr refs)) ∧
          heap_lookup ptr_n heap = some (BlockRep tag zs) ∧
            LENGTH zs = LENGTH left + 1 + LENGTH right ∧
              bc_stack_ref_inv c ts (cen :: v.RefPtr b ptr :: vars) refs (EL (LENGTH left) zs :: x :: xs, heap, be) := by replayed

/- HOL4: bc_stack_ref_inv c ts vars (union refs frame) (xs,heap,be) ∧ lookup ptr refs = SOME x ⇒
  bc_stack_ref_inv c ts vars (union (delete ptr refs) (insert ptr x frame)) (xs,heap,be) -/
theorem bc_stack_ref_inv_union_del_ins_lemma {α : Type} [Nonempty α] (c : config) (ts : Nat) (vars : List v) (refs : spt (ref v)) (frame : spt (ref v)) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (ptr : Nat) (x : ref v) :
    bc_stack_ref_inv c ts vars (union refs frame) (xs, heap, be) ∧ lookup ptr refs = some x →
      bc_stack_ref_inv c ts vars (union (delete ptr refs) (sptree.insert ptr x frame)) (xs, heap, be) := by
  hol4 ⟨⟩ (rw_ []
  \\ irule bc_stack_ref_inv_swap_refs
  \\ last_x_assum irule_at
  \\ rw_ []
  \\ rewrite_tac [sptree.lookup_union, sptree.lookup_delete]
  \\ simp_ [lookup_insert]
  \\ Cases_on (lookup n refs)
  \\ gvs []
  \\ rw_ []
  \\ gvs [])

/- HOL4: bc_stack_ref_inv c ts2 (res::RefPtr b ptr::vars) refs
    (zs❲LENGTH left❳::Pointer ptr_n (Word (ptr_bits c tag (LENGTH left + (LENGTH right + 1))))::xs,heap,be) ∧
  heap_lookup ptr_n heap = SOME (BlockRep tag zs) ∧ lookup ptr refs = SOME (MutBlock tag F left cen right) ⇒
  bc_stack_ref_inv c (SUC ts2) (Block ts2 tag (left ++ [res] ++ right)::vars)
    (insert ptr (MutBlock tag T left cen right) refs)
    (Pointer ptr_n (Word (ptr_bits c tag (LENGTH left + (LENGTH right + 1))))::xs,heap,be) -/
theorem bc_stack_ref_inv_MutBlock_F {α : Type} [Nonempty α] (c : config) (ts2 : Nat) (res : v) (b : Prop) (ptr : Nat) (vars : List v) (refs : spt (ref v)) (left : List v) (zs : List (heap_address (word_loc α))) (ptr_n : Nat) (tag : Nat) (right : List v) (xs : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (data_to_word_memoryProof.tag × List (word_loc α)))) (be : Prop) (cen : v) :
    bc_stack_ref_inv c ts2 (res :: v.RefPtr b ptr :: vars) refs
          (EL (LENGTH left) zs ::
              heap_address.Pointer ptr_n (Word (ptr_bits c tag (LENGTH left + (LENGTH right + 1)))) :: xs,
            heap, be) ∧
        heap_lookup ptr_n heap = some (BlockRep tag zs) ∧ lookup ptr refs = some (MutBlock tag False left cen right) →
      bc_stack_ref_inv c (Nat.succ ts2) (v.Block ts2 tag (APPEND (APPEND left [res]) right) :: vars)
        (sptree.insert ptr (MutBlock tag True left cen right) refs)
        (heap_address.Pointer ptr_n (Word (ptr_bits c tag (LENGTH left + (LENGTH right + 1)))) :: xs, heap, be) := by replayed

/- HOL4: ∀v refs ts_opt v' refs' ts' ts vars w frame x xs.
    finalise_cons v refs ts_opt = SOME (v',refs',ts') ∧ ts_opt = SOME ts ∧ bc_stack_ref_inv c ts (v::vars) (union refs frame) (x::xs,heap,be) ⇒
    IS_SOME ts' ∧ bc_stack_ref_inv c (THE ts') (v'::vars) (union refs' frame) (x::xs,heap,be) -/
theorem bc_stack_ref_inv_FinaliseCons_lemma {β α : Type} [Nonempty β] [Nonempty α] (c : config) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (be : Prop) (v : dataSem.v) (refs : spt (ref dataSem.v)) (ts_opt : Option Nat) (v' : dataSem.v) (refs' : spt (ref dataSem.v)) (ts' : Option Nat) (ts : Nat) (vars : List dataSem.v) (w : α) (frame : spt (ref dataSem.v)) (x : heap_address (word_loc β)) (xs : List (heap_address (word_loc β))) :
    finalise_cons v refs ts_opt = some (v', refs', ts') ∧
        ts_opt = some ts ∧ bc_stack_ref_inv c ts (v :: vars) (union refs frame) (x :: xs, heap, be) →
      IS_SOME ts' ∧ bc_stack_ref_inv c (THE ts') (v' :: vars) (union refs' frame) (x :: xs, heap, be) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v,w)::vars) ∧ finalise_cons v refs (SOME ts) = SOME (v',refs',ts') ⇒
  IS_SOME ts' ∧ memory_rel c be (THE ts') refs' sp st m dm ((v',w)::vars) -/
theorem memory_rel_FinaliseCons {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) (v' : dataSem.v) (refs' : spt (ref dataSem.v)) (ts' : Option Nat) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) ∧ finalise_cons v refs (some ts) = some (v', refs', ts') →
      IS_SOME ts' ∧ memory_rel c be (THE ts') refs' sp st m dm ((v', w) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ tag < dimword (:α) DIV 4 ∧ ¬is_exn_tag tag ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Block 0 tag [],Word (BlockNil tag))::vars) -/
theorem memory_rel_Cons_empty {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (tag : Nat) :
    memory_rel c be ts refs sp st m dm vars ∧ tag < dimword α / 4 ∧ ¬is_exn_tag tag ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm ((v.Block 0 tag [], Word (BlockNil tag)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ tag < dimword (:α) DIV 4 ∧ ¬is_exn_tag tag ∧ good_dimindex (:α) ∧
  w = BlockNil tag ⇒
  memory_rel c be ts refs sp st m dm ((Block 0 tag [],Word w)::vars) -/
theorem IMP_memory_rel_Cons_empty {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (tag : Nat) (w : word α) :
    memory_rel c be ts refs sp st m dm vars ∧ tag < dimword α / 4 ∧ ¬is_exn_tag tag ∧ good_dimindex α ∧ w = BlockNil tag →
      memory_rel c be ts refs sp st m dm ((v.Block 0 tag [], Word w) :: vars) := by
  hol4 ⟨⟩ (metis_tac [memory_rel_Cons_empty])

/- HOL4: memory_rel c be ts refs sp st m dm (ZIP (vals,ws) ++ vars) ∧ LENGTH vals = LENGTH ws ∧
  encode_header c 2 (LENGTH ws) = SOME hd ∧ new ∉ domain refs ∧ LENGTH ws < sp ∧ good_dimindex (:α) ⇒
  ∃eoh curr trig m1.
    FLOOKUP st EndOfHeap = SOME (Word eoh) ∧ FLOOKUP st TriggerGC = SOME (Word trig) ∧
    FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w = eoh − bytes_in_word * n2w (LENGTH ws + 1);
       w1 = trig − bytes_in_word * n2w (LENGTH ws + 1)
     in
       store_list w (Word (n2w hd)::ws) m dm = SOME m1 ∧
       memory_rel c be ts (insert new (ValueArray vals) refs) (sp − (LENGTH ws + 1))
         st⟨TriggerGC ↦ Word w1; EndOfHeap ↦ Word w⟩ m1 dm ((RefPtr T new,make_ptr c (w − curr) 0w (LENGTH ws))::vars)) -/
theorem memory_rel_Ref {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vals : List v) (ws : List (word_loc α)) (vars : List (v × word_loc α)) (hd : Nat) (new : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND (ZIP (vals, ws)) vars) ∧
        LENGTH vals = LENGTH ws ∧
          encode_header c 2 (LENGTH ws) = some hd ∧ ¬IN new (domain refs) ∧ LENGTH ws < sp ∧ good_dimindex α →
      ∃ eoh curr trig m1,
        FLOOKUP st EndOfHeap = some (Word eoh) ∧
          FLOOKUP st TriggerGC = some (Word trig) ∧
            FLOOKUP st CurrHeap = some (Word curr) ∧
              let w := word_sub eoh (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))));
              let w1 := word_sub trig (word_mul bytes_in_word (n2w (LENGTH ws + (1 : Nat))));
              store_list w (Word (n2w hd) :: ws) m dm = some m1 ∧
                memory_rel c be ts (sptree.insert new (ValueArray vals) refs) (sp - (LENGTH ws + (1 : Nat)))
                  (FUPDATE (FUPDATE st (EndOfHeap, Word w)) (TriggerGC, Word w1)) m1 dm
                  ((v.RefPtr True new, make_ptr c (word_sub w curr) (n2w 0 : word β) (LENGTH ws)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v,w)::vars) ∧
  encode_header c (case ev of Evaluated => 14 | NotEvaluated => 6) 1 = SOME hd ∧ new ∉ domain refs ∧
  (ev = Evaluated ⇒ dest_thunk v refs = NotThunk) ∧ 2 ≤ sp ∧ good_dimindex (:α) ⇒
  ∃eoh curr trig m1.
    FLOOKUP st EndOfHeap = SOME (Word eoh) ∧ FLOOKUP st TriggerGC = SOME (Word trig) ∧
    FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w' = eoh − bytes_in_word * 2w;
       w1 = trig − bytes_in_word * 2w
     in
       store_list w' [Word (n2w hd); w] m dm = SOME m1 ∧
       memory_rel c be ts (insert new (Thunk ev v) refs) (sp − 2) st⟨TriggerGC ↦ Word w1; EndOfHeap ↦ Word w'⟩ m1 dm
         ((RefPtr F new,make_ptr c (w' − curr) 0w 1)::vars)) -/
theorem memory_rel_AllocThunk {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) (ev : thunk_mode) (hd : Nat) (new : Nat) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) ∧
        encode_header c
              (match ev with
              | .Evaluated => 14
              | .NotEvaluated => 6)
              1 =
            some hd ∧
          ¬IN new (domain refs) ∧
            (ev = Evaluated → dest_thunk v refs = dest_thunk_ret.NotThunk) ∧ 2 ≤ sp ∧ good_dimindex α →
      ∃ eoh curr trig m1,
        FLOOKUP st EndOfHeap = some (Word eoh) ∧
          FLOOKUP st TriggerGC = some (Word trig) ∧
            FLOOKUP st CurrHeap = some (Word curr) ∧
              let w' := word_sub eoh (word_mul bytes_in_word (n2w 2));
              let w1 := word_sub trig (word_mul bytes_in_word (n2w 2));
              store_list w' [Word (n2w hd), w] m dm = some m1 ∧
                memory_rel c be ts (sptree.insert new (bvlSem.Thunk ev v) refs) (sp - (2 : Nat))
                  (FUPDATE (FUPDATE st (EndOfHeap, Word w')) (TriggerGC, Word w1)) m1 dm
                  ((dataSem.v.RefPtr False new, make_ptr c (word_sub w' curr) (n2w 0 : word β) (1 : Nat)) :: vars) := by replayed_by_kernel

/- HOL4: memory_rel c be ts refs sp st m dm vars ⇒
  ∃free.
    FLOOKUP st NextFree = SOME (Word free) ∧
    ∀n. n < sp ⇒ (let a = free + bytes_in_word * n2w n in a ∈ dm ∧ memory_rel c be ts refs sp st m⦇a ↦ w⦈ dm vars) -/
theorem memory_rel_write {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (w : word_loc α) :
    memory_rel c be ts refs sp st m dm vars →
      ∃ free,
        FLOOKUP st NextFree = some (Word free) ∧
          ∀ (n : Nat),
            n < sp →
              let a := word_add free (word_mul bytes_in_word (n2w n));
              IN a dm ∧ memory_rel c be ts refs sp st (UPDATE a w m) dm vars := by replayed

/- HOL4: ∀ws aa frame n.
    (word_list aa ws * SEP_T) (fun2set (m,dm)) ∧ (word_list_exists aa n * frame) (fun2set (m,dm)) ∧ LENGTH ws ≤ n ⇒
    (word_list aa ws * word_list_exists (aa + bytes_in_word * n2w (LENGTH ws)) (n − LENGTH ws) * frame) (fun2set (m,dm)) -/
theorem word_list_AND_word_list_exists_IMP {α β : Type} [Nonempty α] [Nonempty β] (m : word β → α) (dm : word β → Prop) (ws : List α) (aa : word β) (frame : (word β × α → Prop) → Prop) (n : Nat) :
    STAR (word_list aa ws) SEP_T (fun2set (m, dm)) ∧
        STAR (word_list_exists aa n) frame (fun2set (m, dm)) ∧ LENGTH ws ≤ n →
      STAR
        (STAR (word_list aa ws)
          (word_list_exists (word_add aa (word_mul bytes_in_word (n2w (LENGTH ws)))) (n - LENGTH ws)))
        frame (fun2set (m, dm)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (ZIP (vals,ws) ++ vars) ∧ LENGTH vals = LENGTH ws ∧ (vals = [] ⇒ is_exn_tag tag) ∧
  encode_header c (4 * tag) (LENGTH ws) = SOME hd ∧ LENGTH ws < sp ∧ good_dimindex (:α) ⇒
  ∃free curr m1.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    ((word_list free (Word (n2w hd)::ws) * SEP_T) (fun2set (m,dm)) ⇒
     memory_rel c be (if vals = [] then ts else (ts + 1)) refs (sp − (LENGTH ws + 1))
       st⟨NextFree ↦ Word (free + bytes_in_word * n2w (LENGTH ws + 1))⟩ m dm
       ((Block (if vals = [] then 0 else ts) tag vals,make_cons_ptr c (free − curr) tag (LENGTH ws))::vars)) -/
theorem memory_rel_Cons_alt {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vals : List v) (ws : List (word_loc α)) (vars : List (v × word_loc α)) (tag : Nat) (hd : Nat) :
    memory_rel c be ts refs sp st m dm (APPEND (ZIP (vals, ws)) vars) ∧
        LENGTH vals = LENGTH ws ∧
          (vals = [] → is_exn_tag tag) ∧
            encode_header c (((4 : Nat) : Nat) * tag) (LENGTH ws) = some hd ∧ LENGTH ws < sp ∧ good_dimindex α →
      ∃ (free : word α),
        ∃ (curr : word α),
          ∃ (m1 : β),
            FLOOKUP st NextFree = some (Word free) ∧
              FLOOKUP st CurrHeap = some (Word curr) ∧
                (STAR (word_list free (Word (n2w hd) :: ws)) SEP_T (fun2set (m, dm)) →
                  memory_rel c be (if vals = [] then ts else ts + ((1 : Nat) : Nat)) refs
                    (sp - (LENGTH ws + ((1 : Nat) : Nat)))
                    (FUPDATE st
                      (NextFree, Word (word_add free (word_mul bytes_in_word (n2w (LENGTH ws + ((1 : Nat) : Nat)))))))
                    m dm
                    ((v.Block (if vals = [] then (0 : Nat) else ts) tag vals,
                        make_cons_ptr c (word_sub free curr) tag (LENGTH ws)) ::
                      vars)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v,w)::vars) ⇒ memory_rel c be ts refs sp st m dm (REPLICATE n (v,w) ++ vars) -/
theorem memory_rel_REPLICATE {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) (n : Nat) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) →
      memory_rel c be ts refs sp st m dm (APPEND (REPLICATE n (v, w)) vars) := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ Induct_on n
  \\ fs [REPLICATE]
  \\ rw_ []
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm ((v,w)::vars) ∧ encode_header c 2 n = SOME hd ∧ new ∉ domain refs ∧ n < sp ∧
  good_dimindex (:α) ⇒
  ∃eoh curr trig m1.
    FLOOKUP st EndOfHeap = SOME (Word eoh) ∧ FLOOKUP st TriggerGC = SOME (Word trig) ∧
    FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w' = eoh − bytes_in_word * n2w (n + 1);
       w1 = trig − bytes_in_word * n2w (n + 1)
     in
       store_list w' (Word (n2w hd)::REPLICATE n w) m dm = SOME m1 ∧
       memory_rel c be ts (insert new (ValueArray (REPLICATE n v)) refs) (sp − (n + 1))
         st⟨TriggerGC ↦ Word w1; EndOfHeap ↦ Word w'⟩ m1 dm ((RefPtr T new,make_ptr c (w' − curr) 0w n)::vars)) -/
theorem memory_rel_RefArray {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) (n : Nat) (hd : Nat) (new : Nat) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) ∧
        encode_header c 2 n = some hd ∧ ¬IN new (domain refs) ∧ n < sp ∧ good_dimindex α →
      ∃ eoh curr trig m1,
        FLOOKUP st EndOfHeap = some (Word eoh) ∧
          FLOOKUP st TriggerGC = some (Word trig) ∧
            FLOOKUP st CurrHeap = some (Word curr) ∧
              let w' := word_sub eoh (word_mul bytes_in_word (n2w (n + (1 : Nat))));
              let w1 := word_sub trig (word_mul bytes_in_word (n2w (n + (1 : Nat))));
              store_list w' (Word (n2w hd) :: REPLICATE n w) m dm = some m1 ∧
                memory_rel c be ts (sptree.insert new (ValueArray (REPLICATE n v)) refs) (sp - (n + (1 : Nat)))
                  (FUPDATE (FUPDATE st (EndOfHeap, Word w')) (TriggerGC, Word w1)) m1 dm
                  ((dataSem.v.RefPtr True new, make_ptr c (word_sub w' curr) (n2w 0 : word β) n) :: vars) := by replayed

/- HOL4: (∀n. 0 < n ⇒ ∀x r. x + r DIV n = (x * n + r) DIV n) ∧ ∀n. 0 < n ⇒ ∀x r. r DIV n + x = (r + x * n) DIV n -/
theorem ADD_DIV_EQ :
    (∀ (n : Nat), 0 < n → ∀ (x r : Nat), x + r / n = (x * n + r) / n) ∧
      ∀ (n : Nat), 0 < n → ∀ (x r : Nat), r / n + x = (r + x * n) / n := by replayed

/- HOL4: good_dimindex (:α) ⇒ set_byte a w (word_of_byte (w2w w)) be = word_of_byte (w2w w) -/
theorem set_byte_word_of_byte {α : Type} [Nonempty α] (a : word α) (w : word (Fin 8)) (be : Prop) :
    good_dimindex α → set_byte a w (word_of_byte (w2w w)) be = word_of_byte (w2w w) := by replayed

/- HOL4: good_dimindex (:α) ⇒ w2w (word_of_byte (w2w w)) = w -/
theorem w2w_word_of_byte_w2w {α : Type} [Nonempty α] (w : word (Fin 8)) :
    good_dimindex α → w2w (word_of_byte (w2w w) : word α) = w := by replayed

/- HOL4: ∀n m. good_dimindex (:α) ⇒ write_bytes (REPLICATE m w) (REPLICATE n (word_of_byte (w2w w))) be = REPLICATE n (word_of_byte (w2w w)) -/
theorem write_bytes_REPLICATE {α : Type} [Nonempty α] (w : word (Fin 8)) (be : Prop) (n : Nat) (m : Nat) :
    good_dimindex α →
      (write_bytes (REPLICATE m w) (REPLICATE n (word_of_byte (w2w w))) be : List (word α)) =
        REPLICATE n (word_of_byte (w2w w)) := by replayed

/- HOL4: m ≤ l ⇒ 2 ** m ≤ 2 ** l -/
theorem IMP_EXP_LESS (m : Nat) (l : Nat) : m ≤ l → 2 ^ m ≤ 2 ^ l := by replayed

/- HOL4: l = k + shift (dimindex (:α)) ∧ t < k ∧ n DIV i < 2 ** t ∧ l = dimindex (:α) ∧ i = 2 ** shift (dimindex (:α)) ∧ n < dimword (:α) ⇒
  n2w n ≪ (k − t) ⋙ (l − t) = n2w (n DIV i) -/
theorem shift_shift_lemma {α : Type} [Nonempty α] (l : Nat) (k : Nat) (t : Nat) (n : Nat) (i : Nat) :
    l = k + word_shift (dimindex α) ∧
        t < k ∧ n / i < (2 : Nat) ^ t ∧ l = dimindex α ∧ i = (2 : Nat) ^ word_shift (dimindex α) ∧ n < dimword α →
      (word_lsr (word_lsl (n2w n) (k - t)) (l - t) : word α) = n2w (n / i) := by
  rintro ⟨hl, ht, hbound, hd, rfl, _⟩
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [word_lsr, word_lsl, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    n2w, n2w, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  by_cases h : j < t
  · have idx : l - t + j - (k - t) = word_shift (dimindex α) + j := by omega
    simp [idx, show l - t + j < dimindex α by omega,
      show ¬ l - t + j < k - t by omega, show word_shift (dimindex α) + j < dimindex α by omega,
      hj, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  · have hj' := Nat.lt_of_lt_of_le hbound
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h))
    simp [show ¬ l - t + j < dimindex α by omega, Nat.testBit_lt_two_pow hj']

/- HOL4: ∀xs ys vals be.
    write_bytes vals (xs ++ ys) be =
    write_bytes vals xs be ++ write_bytes (DROP (dimindex (:α) DIV 8 * LENGTH xs) vals) ys be -/
theorem write_bytes_APPEND {α : Type} [Nonempty α] (xs : List (word α)) (ys : List (word α)) (vals : List (word (Fin 8))) (be : Prop) :
    write_bytes vals (APPEND xs ys) be =
      APPEND (write_bytes vals xs be) (write_bytes (DROP (dimindex α / 8 * LENGTH xs) vals) ys be) := by replayed

/- HOL4: ∀n1 n2.
    set_byte (n2w n1) b1 (set_byte (n2w n2) b2 w be) be =
    if n1 = n2 then set_byte (n2w n1) b1 w be
    else if n1 < dimindex (:α) DIV 8 ∧ n2 < dimindex (:α) DIV 8 ∧ good_dimindex (:α) ∧ n2 ≠ n1 then
      set_byte (n2w n2) b2 (set_byte (n2w n1) b1 w be) be
    else set_byte (n2w n1) b1 (set_byte (n2w n2) b2 w be) be -/
theorem set_byte_sort {α : Type} [Nonempty α] (b1 : word (Fin 8)) (b2 : word (Fin 8)) (w : word α) (be : Prop) (n1 : Nat) (n2 : Nat) :
    set_byte (n2w n1) b1 (set_byte (n2w n2) b2 w be) be =
      if n1 = n2 then set_byte (n2w n1) b1 w be
      else
        if n1 < dimindex α / 8 ∧ n2 < dimindex α / 8 ∧ good_dimindex α ∧ ¬n2 = n1 then
          set_byte (n2w n2) b2 (set_byte (n2w n1) b1 w be) be
        else set_byte (n2w n1) b1 (set_byte (n2w n2) b2 w be) be := by replayed

/- HOL4: good_dimindex (:α) ⇒
  ∀x h h'.
    (set_byte 0w x h be = set_byte 0w x h' be ⇔ set_byte 0w ARB h be = set_byte 0w ARB h' be) ∧
    (set_byte 1w x h be = set_byte 1w x h' be ⇔ set_byte 1w ARB h be = set_byte 1w ARB h' be) ∧
    (set_byte 2w x h be = set_byte 2w x h' be ⇔ set_byte 2w ARB h be = set_byte 2w ARB h' be) ∧
    (set_byte 3w x h be = set_byte 3w x h' be ⇔ set_byte 3w ARB h be = set_byte 3w ARB h' be) ∧
    (set_byte 4w x h be = set_byte 4w x h' be ⇔ set_byte 4w ARB h be = set_byte 4w ARB h' be) ∧
    (set_byte 5w x h be = set_byte 5w x h' be ⇔ set_byte 5w ARB h be = set_byte 5w ARB h' be) ∧
    (set_byte 6w x h be = set_byte 6w x h' be ⇔ set_byte 6w ARB h be = set_byte 6w ARB h' be) ∧
    (set_byte 7w x h be = set_byte 7w x h' be ⇔ set_byte 7w ARB h be = set_byte 7w ARB h' be) -/
theorem set_byte_eq_ARB {α : Type} [Nonempty α] (be : Prop) :
    good_dimindex α →
      ∀ (x : word (Fin 8)) (h h' : word α),
        (set_byte (n2w 0) x h be = set_byte (n2w 0) x h' be) = (set_byte (n2w 0) ARB h be = set_byte (n2w 0) ARB h' be) ∧
          (set_byte (n2w 1) x h be = set_byte (n2w 1) x h' be) =
              (set_byte (n2w 1) ARB h be = set_byte (n2w 1) ARB h' be) ∧
            (set_byte (n2w 2) x h be = set_byte (n2w 2) x h' be) =
                (set_byte (n2w 2) ARB h be = set_byte (n2w 2) ARB h' be) ∧
              (set_byte (n2w 3) x h be = set_byte (n2w 3) x h' be) =
                  (set_byte (n2w 3) ARB h be = set_byte (n2w 3) ARB h' be) ∧
                (set_byte (n2w 4) x h be = set_byte (n2w 4) x h' be) =
                    (set_byte (n2w 4) ARB h be = set_byte (n2w 4) ARB h' be) ∧
                  (set_byte (n2w 5) x h be = set_byte (n2w 5) x h' be) =
                      (set_byte (n2w 5) ARB h be = set_byte (n2w 5) ARB h' be) ∧
                    (set_byte (n2w 6) x h be = set_byte (n2w 6) x h' be) =
                        (set_byte (n2w 6) ARB h be = set_byte (n2w 6) ARB h' be) ∧
                      (set_byte (n2w 7) x h be = set_byte (n2w 7) x h' be) =
                        (set_byte (n2w 7) ARB h be = set_byte (n2w 7) ARB h' be) := by replayed

/- HOL4: good_dimindex (:α) ∧ LENGTH bs' = LENGTH bs ∧
  bytes_to_word (dimindex (:α) DIV 8) 0w bs h be = bytes_to_word (dimindex (:α) DIV 8) 0w bs h' be ⇒
  bytes_to_word (dimindex (:α) DIV 8) 0w bs' h be = bytes_to_word (dimindex (:α) DIV 8) 0w bs' h' be -/
theorem bytes_to_word_eq_lemma {α : Type} [Nonempty α] (bs' : List (word (Fin 8))) (bs : List (word (Fin 8))) (h : word α) (be : Prop) (h' : word α) :
    good_dimindex α ∧
        LENGTH bs' = LENGTH bs ∧
          bytes_to_word (dimindex α / 8) (n2w 0) bs h be = bytes_to_word (dimindex α / 8) (n2w 0) bs h' be →
      bytes_to_word (dimindex α / 8) (n2w 0) bs' h be = bytes_to_word (dimindex α / 8) (n2w 0) bs' h' be := by replayed

/- HOL4: good_dimindex (:α) ⇒
  ∀w1 w2 bs bs'.
    write_bytes bs w1 be = write_bytes bs w2 be ∧ LENGTH w1 = LENGTH w2 ∧ LENGTH bs' = LENGTH bs ⇒
    write_bytes bs' w1 be = write_bytes bs' w2 be -/
theorem write_bytes_inj_lemma {α : Type} [Nonempty α] (be : Prop) :
    good_dimindex α →
      ∀ (w1 w2 : List (word α)) (bs bs' : List (word (Fin 8))),
        write_bytes bs w1 be = write_bytes bs w2 be ∧ LENGTH w1 = LENGTH w2 ∧ LENGTH bs' = LENGTH bs →
          write_bytes bs' w1 be = write_bytes bs' w2 be := by
  hol4 ⟨⟩ (strip_tac
  \\ Induct
  >- rw_ []
  \\ rw_ [Once write_bytes_def]
  \\ Cases_on w2
  \\ fs [write_bytes_def]
  \\ rw_ []
  >- (match_mp_tac bytes_to_word_eq_lemma
   \\ fs [])
  \\ first_x_assum match_mp_tac
  \\ rw_ []
  \\ asm_exists_tac
  \\ simp_ [])

/- HOL4: dimindex (:α) = 64 ⇒
  set_byte 0w b1
    (set_byte 1w b2
       (set_byte 2w b3
          (set_byte 3w b4 (set_byte 4w b5 (set_byte 5w b6 (set_byte 6w b7 (set_byte 7w b8 x be) be) be) be) be) be) be)
    be =
  set_byte 0w b1
    (set_byte 1w b2
       (set_byte 2w b3
          (set_byte 3w b4 (set_byte 4w b5 (set_byte 5w b6 (set_byte 6w b7 (set_byte 7w b8 y be) be) be) be) be) be) be)
    be -/
theorem set_byte_all_64 {α : Type} [Nonempty α] (b1 : word (Fin 8)) (b2 : word (Fin 8)) (b3 : word (Fin 8)) (b4 : word (Fin 8)) (b5 : word (Fin 8)) (b6 : word (Fin 8)) (b7 : word (Fin 8)) (b8 : word (Fin 8)) (x : word α) (be : Prop) (y : word α) :
    dimindex α = 64 →
      set_byte (n2w 0) b1
          (set_byte (n2w 1) b2
            (set_byte (n2w 2) b3
              (set_byte (n2w 3) b4
                (set_byte (n2w 4) b5 (set_byte (n2w 5) b6 (set_byte (n2w 6) b7 (set_byte (n2w 7) b8 x be) be) be) be) be)
              be)
            be)
          be =
        set_byte (n2w 0) b1
          (set_byte (n2w 1) b2
            (set_byte (n2w 2) b3
              (set_byte (n2w 3) b4
                (set_byte (n2w 4) b5 (set_byte (n2w 5) b6 (set_byte (n2w 6) b7 (set_byte (n2w 7) b8 y be) be) be) be) be)
              be)
            be)
          be := by
  hol4 ⟨⟩ (Cases_on be
  \\ rw_ [set_byte_def, byte_index_def, dimword_def, word_slice_alt_def]
  \\ word_bit_eq [])

/- HOL4: dimindex (:α) = 32 ⇒
  set_byte 0w b1 (set_byte 1w b2 (set_byte 2w b3 (set_byte 3w b8 x be) be) be) be =
  set_byte 0w b1 (set_byte 1w b2 (set_byte 2w b3 (set_byte 3w b8 y be) be) be) be -/
theorem set_byte_all_32 {α : Type} [Nonempty α] (b1 : word (Fin 8)) (b2 : word (Fin 8)) (b3 : word (Fin 8)) (b8 : word (Fin 8)) (x : word α) (be : Prop) (y : word α) :
    dimindex α = 32 →
      set_byte (n2w 0) b1 (set_byte (n2w 1) b2 (set_byte (n2w 2) b3 (set_byte (n2w 3) b8 x be) be) be) be =
        set_byte (n2w 0) b1 (set_byte (n2w 1) b2 (set_byte (n2w 2) b3 (set_byte (n2w 3) b8 y be) be) be) be := by
  hol4 ⟨⟩ (Cases_on be
  \\ rw_ [set_byte_def, byte_index_def, dimword_def, word_slice_alt_def]
  \\ word_bit_eq [])

/- HOL4: dimindex (:α) = 64 ⇒
  word_of_byte (w2w w) =
  set_byte 0w w
    (set_byte 1w w
       (set_byte 2w w (set_byte 3w w (set_byte 4w w (set_byte 5w w (set_byte 6w w (set_byte 7w w x be) be) be) be) be)
          be) be) be -/
theorem word_of_byte_set_byte_64 {α : Type} [Nonempty α] (w : word (Fin 8)) (x : word α) (be : Prop) :
    dimindex α = 64 →
      word_of_byte (w2w w) =
        set_byte (n2w 0) w
          (set_byte (n2w 1) w
            (set_byte (n2w 2) w
              (set_byte (n2w 3) w
                (set_byte (n2w 4) w (set_byte (n2w 5) w (set_byte (n2w 6) w (set_byte (n2w 7) w x be) be) be) be) be)
              be)
            be)
          be := by replayed

/- HOL4: dimindex (:α) = 32 ⇒
  word_of_byte (w2w w) = set_byte 0w w (set_byte 1w w (set_byte 2w w (set_byte 3w w x be) be) be) be -/
theorem word_of_byte_set_byte_32 {α : Type} [Nonempty α] (w : word (Fin 8)) (x : word α) (be : Prop) :
    dimindex α = 32 →
      word_of_byte (w2w w) =
        set_byte (n2w 0) w (set_byte (n2w 1) w (set_byte (n2w 2) w (set_byte (n2w 3) w x be) be) be) be := by replayed

/- HOL4: ∀ws bs be ws'.
    good_dimindex (:α) ∧ LENGTH ws = LENGTH ws' ∧ LENGTH ws < byte_len (dimindex (:α)) (LENGTH bs) ⇒
    write_bytes bs ws be = write_bytes bs ws' be -/
theorem write_bytes_change_extra {α : Type} [Nonempty α] (ws : List (word α)) (bs : List (word (Fin 8))) (be : Prop) (ws' : List (word α)) :
    good_dimindex α ∧ LENGTH ws = LENGTH ws' ∧ LENGTH ws < byte_len (dimindex α) (LENGTH bs) →
      write_bytes bs ws be = write_bytes bs ws' be := by replayed

/- HOL4: (∀w be b a. last_bytes 0 b a w be = w) ∧
  (∀w n be b a.
     last_bytes <..num comp'n..> b a w be = set_byte a b (last_bytes (<..num comp'n..> − 1) b (a + 1w) w be) be) ∧
  ∀w n be b a. last_bytes <..num comp'n..> b a w be = set_byte a b (last_bytes <..num comp'n..> b (a + 1w) w be) be -/
theorem last_bytes_simp {α : Type} [Nonempty α] :
    (∀ (w : word α) (be : Prop) (b : word (Fin 8)) (a : word α), last_bytes 0 b a w be = w) ∧
      (∀ (w : word α) (n : Nat) (be : Prop) (b : word (Fin 8)) (a : word α),
          last_bytes (NUMERAL (BIT1 n)) b a w be =
            set_byte a b (last_bytes (NUMERAL (BIT1 n) - 1) b (word_add a (n2w 1)) w be) be) ∧
        ∀ (w : word α) (n : Nat) (be : Prop) (b : word (Fin 8)) (a : word α),
          last_bytes (NUMERAL (BIT2 n)) b a w be =
            set_byte a b (last_bytes (NUMERAL (BIT1 n)) b (word_add a (n2w 1)) w be) be := by replayed

/- HOL4: ∀n1 n k a w. n ≤ k ∧ b1 = b2 ∧ n1 = n ⇒ bytes_to_word k a (REPLICATE n b2) w be = last_bytes n1 b1 a w be -/
theorem last_bytes_bytes_to_word_REPLICATE {α : Type} [Nonempty α] (b1 : word (Fin 8)) (b2 : word (Fin 8)) (be : Prop) (n1 : Nat) (n : Nat) (k : Nat) (a : word α) (w : word α) :
    n ≤ k ∧ b1 = b2 ∧ n1 = n → bytes_to_word k a (REPLICATE n b2) w be = last_bytes n1 b1 a w be := by replayed

/- HOL4: ∀a b e t. a < b ∧ t < e ⇒ a * e + t < b * e -/
theorem byte_header_mul_bound (a : Nat) (b : Nat) (e : Nat) (t : Nat) : a < b ∧ t < e → a * e + t < b * e := by replayed

/- HOL4: ∀n k e t. 0 < k ∧ t < 2 ** e ⇒ (n * 2 ** e + t) DIV (k * 2 ** e) = n DIV k -/
theorem byte_header_div (n : Nat) (k : Nat) (e : Nat) (t : Nat) :
    0 < k ∧ t < 2 ^ e → (n * 2 ^ e + t) / (k * 2 ^ e) = n / k := by replayed

/- HOL4: ∀n k e s t. 0 < k ∧ n + k < 2 ** s * k ∧ t < 2 ** e ⇒ ((n + k) * 2 ** e + t) MOD (2 ** s * k * 2 ** e) DIV (k * 2 ** e) = (n + k) DIV k -/
theorem byte_header_decode_mod (n : Nat) (k : Nat) (e : Nat) (s : Nat) (t : Nat) :
    0 < k ∧ n + k < 2 ^ s * k ∧ t < 2 ^ e → ((n + k) * 2 ^ e + t) % (2 ^ s * k * 2 ^ e) / (k * 2 ^ e) = (n + k) / k := by replayed

/- HOL4: s + 7 < 32 ⇒ 2 ** (32 − s) = 4 * 2 ** (30 − s) -/
theorem byte_header_exp_shift32 (s : Nat) : s + 7 < 32 → 2 ^ (32 - s) = 4 * 2 ^ (30 - s) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (32 - s = 2 + (30 - s)) by_ decide_tac
  \\ pop_assum subst_all
  \\ rewrite_tac [arithmetic.EXP_ADD]
  \\ EVAL_TAC)

/- HOL4: s + 7 < 32 ⇒ 2 ** 32 = 2 ** s * 4 * 2 ** (30 − s) -/
theorem byte_header_exp_mod32 (s : Nat) : s + 7 < 32 → 2 ^ 32 = 2 ^ s * 4 * 2 ^ (30 - s) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (32 = s + 2 + (30 - s)) by_ decide_tac
  \\ pop_assum rewrite_with
  \\ rewrite_tac [arithmetic.EXP_ADD]
  \\ EVAL_TAC)

/- HOL4: s + 7 < 64 ⇒ 2 ** (64 − s) = 8 * 2 ** (61 − s) -/
theorem byte_header_exp_shift64 (s : Nat) : s + 7 < 64 → 2 ^ (64 - s) = 8 * 2 ^ (61 - s) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (64 - s = 3 + (61 - s)) by_ decide_tac
  \\ pop_assum subst_all
  \\ rewrite_tac [arithmetic.EXP_ADD]
  \\ EVAL_TAC)

/- HOL4: s + 7 < 64 ⇒ 2 ** 64 = 2 ** s * 8 * 2 ** (61 − s) -/
theorem byte_header_exp_mod64 (s : Nat) : s + 7 < 64 → 2 ^ 64 = 2 ^ s * 8 * 2 ^ (61 - s) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (64 = s + 3 + (61 - s)) by_ decide_tac
  \\ pop_assum rewrite_with
  \\ rewrite_tac [arithmetic.EXP_ADD]
  \\ EVAL_TAC)

/- HOL4: s + 7 < 32 ⇒ 23 < 2 ** (30 − s) -/
theorem byte_header_tag32 (s : Nat) : s + 7 < 32 → 23 < 2 ^ (30 - s) := by replayed

/- HOL4: s + 7 < 64 ⇒ 23 < 2 ** (61 − s) -/
theorem byte_header_tag64 (s : Nat) : s + 7 < 64 → 23 < 2 ^ (61 - s) := by replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 7 < dimindex (:α) ∧
  len + 2 ** shift (dimindex (:α)) < 2 ** (c.len_size + shift (dimindex (:α))) ⇒
  w2n (decode_length c (n2w (make_byte_header c fl len))) = byte_len (dimindex (:α)) len ∧
  len ≤ w2n (decode_length c (n2w (make_byte_header c fl len))) * (dimindex (:α) DIV 8) ∧
  w2n (decode_length c (n2w (make_byte_header c fl len))) ≤ len DIV (dimindex (:α) DIV 8) + 1 -/
theorem decode_length_make_byte_header {α : Type} [Nonempty α] (c : config) (len : Nat) (fl : Prop) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + (7 : Nat) < dimindex α ∧
            len + (2 : Nat) ^ word_shift (dimindex α) <
              (2 : Nat) ^ (data_to_word.recordtype.config.seldef.len_size c + word_shift (dimindex α)) →
      w2n (decode_length c (n2w (make_byte_header c fl len)) : word α) = byte_len (dimindex α) len ∧
        len ≤ w2n (decode_length c (n2w (make_byte_header c fl len)) : word α) * (dimindex α / (8 : Nat)) ∧
          w2n (decode_length c (n2w (make_byte_header c fl len)) : word α) ≤ len / (dimindex α / (8 : Nat)) + (1 : Nat) := by replayed

/- HOL4: ∀n k s. 0 < k ∧ n DIV k + 1 < 2 ** s ⇒ n + k < 2 ** s * k -/
theorem byte_len_limit_num (n : Nat) (k : Nat) (s : Nat) : 0 < k ∧ n / k + 1 < 2 ^ s → n + k < 2 ^ s * k := by
  hol4 ⟨n k s⟩ (rw_ []
  \\ hol_have ((n + k) / k = n / k + 1) by_ (hol_have (n + k = 1 * k + n) by_ decide_tac
   \\ pop_assum subst_all
   \\ fs [arithmetic.ADD_DIV_ADD_DIV])
  \\ hol_have ((n + k) / k < 2 ^ s) by_ fs []
  \\ qpat_x_assum ((n + k) / k < 2 ^ s) mp_tac
  \\ simp_ [arithmetic.DIV_LT_X, MULT_COMM])

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧ byte_len (dimindex (:α)) n < 2 ** c.len_size ⇒
  decode_length c (n2w (make_byte_header c fl n)) = n2w (byte_len (dimindex (:α)) n) ∧
  n + 2 ** shift (dimindex (:α)) < 2 ** (c.len_size + shift (dimindex (:α))) -/
theorem byte_header_exact_from_limit {α : Type} [Nonempty α] (c : config) (n : Nat) (fl : Prop) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α ∧
            byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c →
      (decode_length c (n2w (make_byte_header c fl n)) : word α) = n2w (byte_len (dimindex α) n) ∧
        n + (2 : Nat) ^ word_shift (dimindex α) <
          (2 : Nat) ^ (data_to_word.recordtype.config.seldef.len_size c + word_shift (dimindex α)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ new ∉ domain refs ∧ byte_len (dimindex (:α)) n < sp ∧
  byte_len (dimindex (:α)) n < 2 ** (dimindex (:α) − 4) ∧ byte_len (dimindex (:α)) n < 2 ** c.len_size ∧
  n = LENGTH bytes ∧ good_dimindex (:α) ⇒
  ∃free curr m1.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w' = bytes_in_word * n2w (byte_len (dimindex (:α)) n + 1);
       ws = REPLICATE (byte_len (dimindex (:α)) n) 0w;
       ws = write_bytes bytes ws be
     in
       store_list free (Word (n2w (make_byte_header c fl n))::MAP Word ws) m dm = SOME m1 ∧
       memory_rel c be ts (insert new (ByteArray fl bytes) refs) (sp − (byte_len (dimindex (:α)) n + 1))
         st⟨NextFree ↦ Word (free + w')⟩ m1 dm
         ((RefPtr T new,make_ptr c (free − curr) 0w (byte_len (dimindex (:α)) n))::vars)) -/
theorem memory_rel_RefByte_content {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (new : Nat) (n : Nat) (bytes : List (word (Fin 8))) (fl : Prop) :
    memory_rel c be ts refs sp st m dm vars ∧
        ¬IN new (domain refs) ∧
          byte_len (dimindex α) n < sp ∧
            byte_len (dimindex α) n < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
              byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c ∧
                n = LENGTH bytes ∧ good_dimindex α →
      ∃ free curr m1,
        FLOOKUP st NextFree = some (Word free) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            let w' := (word_mul bytes_in_word (n2w (byte_len (dimindex α) n + (1 : Nat))) : word α);
            let ws := (REPLICATE (byte_len (dimindex α) n) (n2w 0) : List (word α));
            let ws := write_bytes bytes ws be;
            store_list free (Word (n2w (make_byte_header c fl n)) :: MAP Word ws) m dm = some m1 ∧
              memory_rel c be ts (sptree.insert new (bvlSem.ByteArray fl bytes) refs)
                (sp - (byte_len (dimindex α) n + (1 : Nat))) (FUPDATE st (NextFree, Word (word_add free w'))) m1 dm
                ((v.RefPtr True new, make_ptr c (word_sub free curr) (n2w 0 : word α) (byte_len (dimindex α) n)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ new ∉ domain refs ∧ byte_len (dimindex (:α)) n < sp ∧
  byte_len (dimindex (:α)) n < 2 ** (dimindex (:α) − 4) ∧ byte_len (dimindex (:α)) n < 2 ** c.len_size ∧
  good_dimindex (:α) ⇒
  ∃free curr m1.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (let
       w' = bytes_in_word * n2w (byte_len (dimindex (:α)) n + 1);
       ws = REPLICATE (byte_len (dimindex (:α)) n) (Word (word_of_byte (w2w w)));
       nb = n MOD (dimindex (:α) DIV 8);
       ws = ws❲byte_len (dimindex (:α)) n − 1 ↦ Word (last_bytes nb w 0w 0w be)❳
     in
       store_list free (Word (n2w (make_byte_header c fl n))::ws) m dm = SOME m1 ∧
       memory_rel c be ts (insert new (ByteArray fl (REPLICATE n w)) refs) (sp − (byte_len (dimindex (:α)) n + 1))
         st⟨NextFree ↦ Word (free + w')⟩ m1 dm
         ((RefPtr T new,make_ptr c (free − curr) 0w (byte_len (dimindex (:α)) n))::vars)) -/
theorem memory_rel_RefByte_alt {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (new : Nat) (n : Nat) (fl : Prop) (w : word (Fin 8)) :
    memory_rel c be ts refs sp st m dm vars ∧
        ¬IN new (domain refs) ∧
          byte_len (dimindex α) n < sp ∧
            byte_len (dimindex α) n < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
              byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c ∧ good_dimindex α →
      ∃ free curr m1,
        FLOOKUP st NextFree = some (Word free) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧
            let w' := (word_mul bytes_in_word (n2w (byte_len (dimindex α) n + (1 : Nat))) : word α);
            let ws := (REPLICATE (byte_len (dimindex α) n) (Word (word_of_byte (w2w w))) : List (word_loc α));
            let nb := n % (dimindex α / (8 : Nat));
            let ws := LUPDATE (Word (last_bytes nb w (n2w 0) (n2w 0) be)) (byte_len (dimindex α) n - (1 : Nat)) ws;
            store_list free (Word (n2w (make_byte_header c fl n)) :: ws) m dm = some m1 ∧
              memory_rel c be ts (sptree.insert new (bvlSem.ByteArray fl (REPLICATE n w)) refs)
                (sp - (byte_len (dimindex α) n + (1 : Nat))) (FUPDATE st (NextFree, Word (word_add free w'))) m1 dm
                ((v.RefPtr True new, make_ptr c (word_sub free curr) (n2w 0 : word β) (byte_len (dimindex α) n)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (v::vars) ⇒ memory_rel c be ts refs sp st m dm vars -/
theorem memory_rel_tail {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v × word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm (v :: vars) → memory_rel c be ts refs sp st m dm vars := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm (vs ++ vars) ⇒ memory_rel c be ts refs sp st m dm vars -/
theorem memory_rel_drop {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List (v × word_loc α)) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm (APPEND vs vars) → memory_rel c be ts refs sp st m dm vars := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ n ≤ sp ∧ FLOOKUP st NextFree = SOME (Word f) ⇒
  (word_list_exists f n * SEP_T) (fun2set (m,dm)) -/
theorem memory_rel_IMP_word_list_exists {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (n : Nat) (f : word α) :
    memory_rel c be ts refs sp st m dm vars ∧ n ≤ sp ∧ FLOOKUP st NextFree = some (Word f) →
      STAR (word_list_exists f n) SEP_T (fun2set (m, dm)) := by replayed

/- HOL4: get_addr c n u ' 0 -/
theorem get_addr_0 {α : Type} [Nonempty α] (c : config) (n : Nat) (u : word_loc α) :
    fcp_index (get_addr c n u) 0 := by replayed

/- HOL4: word_addr c v = Loc l1 l2 ⇔ l2 = 0 ∧ ∃l2. v = Data (Loc l1 l2) -/
theorem word_addr_eq_Loc {α : Type} [Nonempty α] (c : config) (v : heap_address (word_loc α)) (l1 : Nat) (l2 : Nat) :
    (word_addr c v = Loc l1 l2) = (l2 = 0 ∧ ∃ l2, v = heap_address.Data (Loc l1 l2)) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (MAP FST vars)) ⇒ blocks_unique ts (all_vs refs (CodePtr lab::MAP FST vars)) -/
theorem blocks_unique_CodePtr {α : Type} [Nonempty α] (ts : Nat) (refs : spt (ref v)) (vars : List (v × α)) (lab : Nat) :
    blocks_unique ts (all_vs refs (MAP Prod.fst vars)) →
      blocks_unique ts (all_vs refs (v.CodePtr lab :: MAP Prod.fst vars)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: memory_rel c be ts refs sp st m dm vars ⇒ memory_rel c be ts refs sp st m dm ((CodePtr lab,Loc lab 0)::vars) -/
theorem memory_rel_CodePtr {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (lab : Nat) :
    memory_rel c be ts refs sp st m dm vars → memory_rel c be ts refs sp st m dm ((v.CodePtr lab, Loc lab 0) :: vars) := by replayed

/- HOL4: 4 ≤ p ⇒ ¬BIT 3 (16 * tag + len * 2 ** p + 3) ∧ ¬BIT 2 (16 * tag + len * 2 ** p + 3) -/
theorem block_header_lowbits (p : Nat) (tag : Nat) (len : Nat) :
    4 ≤ p → ¬BIT 3 (16 * tag + len * 2 ^ p + 3) ∧ ¬BIT 2 (16 * tag + len * 2 ^ p + 3) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag vals,v)::vars) ∧ good_dimindex (:α) ⇒
  ∃w. v = Word w ∧
      if vals = [] ∧ ¬is_exn_tag tag then w = n2w (2 * tag) ∧ ¬w ' 0 ∧ tag < dimword (:α) DIV 4 ∧ ts' = 0
      else
        ∃a x hd.
          w ' 0 ∧ ¬word_bit 3 x ∧ ¬word_bit 2 x ∧ get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧
          decode_length c x = n2w (LENGTH vals) ∧ LENGTH vals < 2 ** (dimindex (:α) − 4) ∧
          encode_header c (4 * tag) (LENGTH vals) = SOME hd ∧ x = n2w hd ∧ if vals = [] then ts' = 0 else ts' < ts -/
theorem memory_rel_Block_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (vals : List v) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Block ts' tag vals, v) :: vars) ∧ good_dimindex α →
      ∃ w,
        v = Word w ∧
          if vals = [] ∧ ¬is_exn_tag tag then w = n2w (2 * tag) ∧ ¬fcp_index w 0 ∧ tag < dimword α / 4 ∧ ts' = 0
          else
            ∃ a x hd,
              fcp_index w 0 ∧
                ¬word_bit 3 x ∧
                  ¬word_bit 2 x ∧
                    get_real_addr c st w = some a ∧
                      m a = Word x ∧
                        IN a dm ∧
                          decode_length c x = n2w (LENGTH vals) ∧
                            LENGTH vals < 2 ^ (dimindex α - 4) ∧
                              encode_header c (4 * tag) (LENGTH vals) = some hd ∧
                                x = n2w hd ∧ if vals = [] then ts' = 0 else ts' < ts := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ memory_rel c be ts refs sp st m dm vars ⇒
  memory_rel c be ts refs sp st m dm ((Number i,Word (Smallnum i))::vars) -/
theorem IMP_memory_rel_Number {α : Type} [Nonempty α] (i : Int) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    good_dimindex α ∧ small_int (dimindex α) i ∧ memory_rel c be ts refs sp st m dm vars →
      memory_rel c be ts refs sp st m dm ((v.Number i, Word (Smallnum i)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag vals,ptr)::vars) ∧ good_dimindex (:α) ∧ index < LENGTH vals ⇒
  ∃ptr_w x y.
    ptr = Word ptr_w ∧ get_real_addr c st ptr_w = SOME x ∧ x + bytes_in_word + bytes_in_word * n2w index ∈ dm ∧
    memory_rel c be ts refs sp st m dm
      ((vals❲index❳,m (x + bytes_in_word + bytes_in_word * n2w index))::(Block ts' tag vals,ptr)::vars) -/
theorem memory_rel_El_any {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (vals : List v) (ptr : word_loc α) (vars : List (v × word_loc α)) (index : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Block ts' tag vals, ptr) :: vars) ∧ good_dimindex α ∧ index < LENGTH vals →
      ∃ (ptr_w : word α),
        ∃ (x : word α),
          ∃ (y : word α),
            ptr = Word ptr_w ∧
              get_real_addr c st ptr_w = some x ∧
                IN (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index))) dm ∧
                  memory_rel c be ts refs sp st m dm
                    ((EL index vals, m (word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w index)))) ::
                      (v.Block ts' tag vals, ptr) :: vars) := by replayed

/- HOL4: ∀v vs b m vars a x frame.
    memory_rel c be ts refs sp st m dm ((v,a)::vars) ∧ v_to_list v = SOME vs ∧
    (word_list_exists b (SUC (LENGTH vs)) * frame) (fun2set (m,dm)) ∧ good_dimindex (:α) ∧
    FLOOKUP st NextFree = SOME (Word b) ∧ LENGTH vs < sp ⇒
    ∃xs m1.
      copy_list c st (LENGTH vs) (a,x,b,m,dm) = SOME (b + bytes_in_word * n2w (LENGTH vs + 1),m1) ∧
      LENGTH vs = LENGTH xs ∧ memory_rel c be ts refs sp st m1 dm (ZIP (vs,xs) ++ vars) ∧
      (word_list b (x::xs) * frame) (fun2set (m1,dm)) -/
theorem copy_list_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (v : dataSem.v) (vs : List dataSem.v) (b : word α) (m : word α → word_loc α) (vars : List (dataSem.v × word_loc α)) (a : word_loc α) (x : word_loc α) (frame : (word α × word_loc α → Prop) → Prop) :
    memory_rel c be ts refs sp st m dm ((v, a) :: vars) ∧
        v_to_list v = some vs ∧
          STAR (word_list_exists b (Nat.succ (LENGTH vs))) frame (fun2set (m, dm)) ∧
            good_dimindex α ∧ FLOOKUP st NextFree = some (Word b) ∧ LENGTH vs < sp →
      ∃ xs m1,
        copy_list c st (LENGTH vs) (a, x, b, m, dm) =
            some (word_add b (word_mul bytes_in_word (n2w (LENGTH vs + 1))), m1) ∧
          LENGTH vs = LENGTH xs ∧
            memory_rel c be ts refs sp st m1 dm (APPEND (ZIP (vs, xs)) vars) ∧
              STAR (word_list b (x :: xs)) frame (fun2set (m1, dm)) := by replayed

/- HOL4: v_to_list v = SOME vs ∧ (vs = [] ⇒ is_exn_tag tag) ∧ memory_rel c be ts refs sp st m dm ((v,a)::vars) ∧
  encode_header c (4 * tag) (LENGTH vs) = SOME hd ∧ LENGTH vs < sp ∧ good_dimindex (:α) ⇒
  ∃free curr m1 f1 xs.
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    copy_list c st (LENGTH vs) (a,Word (n2w hd),free,m,dm) = SOME (f1,m1) ∧
    memory_rel c be (if vs = [] then ts else (ts + 1)) refs (sp − (LENGTH vs + 1)) st⟨NextFree ↦ Word f1⟩ m1 dm
      ((Block (if vs = [] then 0 else ts) tag vs,make_cons_ptr c (free − curr) tag (LENGTH vs))::vars) -/
theorem memory_rel_FromList {α β : Type} [Nonempty α] [Nonempty β] (v : dataSem.v) (vs : List dataSem.v) (tag : Nat) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref dataSem.v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (a : word_loc α) (vars : List (dataSem.v × word_loc α)) (hd : Nat) :
    v_to_list v = some vs ∧
        (vs = [] → is_exn_tag tag) ∧
          memory_rel c be ts refs sp st m dm ((v, a) :: vars) ∧
            encode_header c (((4 : Nat) : Nat) * tag) (LENGTH vs) = some hd ∧ LENGTH vs < sp ∧ good_dimindex α →
      ∃ (free : word α),
        ∃ (curr : word α),
          ∃ (m1 : word α → word_loc α),
            ∃ (f1 : word α),
              ∃ (xs : β),
                FLOOKUP st NextFree = some (Word free) ∧
                  FLOOKUP st CurrHeap = some (Word curr) ∧
                    copy_list c st (LENGTH vs) (a, Word (n2w hd), free, m, dm) = some (f1, m1) ∧
                      memory_rel c be (if vs = [] then ts else ts + ((1 : Nat) : Nat)) refs
                        (sp - (LENGTH vs + ((1 : Nat) : Nat))) (FUPDATE st (NextFree, Word f1)) m1 dm
                        ((dataSem.v.Block (if vs = [] then (0 : Nat) else ts) tag vs,
                            make_cons_ptr c (word_sub free curr) tag (LENGTH vs)) ::
                          vars) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (∃ f, FLOOKUP st NextFree = some (Word f)) by_ fs [memory_rel_def, heap_in_memory_store_def]
  \\ rpt_drule copy_list_thm
  \\ hol_have (Nat.succ (LENGTH vs) ≤ sp) by_ decide_tac
  \\ rpt_drule memory_rel_IMP_word_list_exists
  \\ strip_tac
  \\ disch_then drule
  \\ disch_then (qspecl_then [Word (n2w hd)] assume_tac)
  \\ fs []
  \\ rpt_drule memory_rel_Cons_alt
  \\ strip_tac
  \\ fs [])

/- HOL4: s + 2 < d ∧ k < 2 ** (d − (s + 2)) ⇒ BITS (d − s − 1) 2 (4 * k + n * 2 ** (d − s) + 3) = k -/
theorem header_bits (s : Nat) (d : Nat) (k : Nat) (n : Nat) :
    s + 2 < d ∧ k < 2 ^ (d - (s + 2)) → BITS (d - s - 1) 2 (4 * k + n * 2 ^ (d - s) + 3) = k := by replayed

/- HOL4: s + 2 < d ∧ k < 2 ** (d − (s + 2)) ⇒ SLICE (d − s − 1) 2 (4 * k + n * 2 ** (d − s) + 3) = 4 * k -/
theorem header_slice (s : Nat) (d : Nat) (k : Nat) (n : Nat) :
    s + 2 < d ∧ k < 2 ^ (d - (s + 2)) → SLICE (d - s - 1) 2 (4 * k + n * 2 ^ (d - s) + 3) = 4 * k := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [bit.SLICE_THM]
  \\ with_thm header_bits (qspecl_then [s, n, k, d] mp_tac)
  \\ fs [])

/- HOL4: s + 2 < d ∧ k < 2 ** (d − (s + 2)) ⇒ SLICE (d − (s + 1)) 2 (4 * k + (n * 2 ** (d − s) + 3)) = 4 * k -/
theorem header_slice_right (s : Nat) (d : Nat) (k : Nat) (n : Nat) :
    s + 2 < d ∧ k < 2 ^ (d - (s + 2)) → SLICE (d - (s + 1)) 2 (4 * k + (n * 2 ^ (d - s) + 3)) = 4 * k := by replayed

/- HOL4: s + 2 < d ∧ k < 2 ** (d − (s + 2)) ⇒ 4 * k < 2 ** d -/
theorem header_four_bound (s : Nat) (d : Nat) (k : Nat) : s + 2 < d ∧ k < 2 ^ (d - (s + 2)) → 4 * k < 2 ^ d := by replayed

/- HOL4: c.len_size < dimindex (:α) ⇒ tag_mask c && w = (dimindex (:α) − c.len_size − 1 '' 2) w -/
theorem tag_mask_slice {α : Type} [Nonempty α] (c : config) (w : word α) :
    data_to_word.recordtype.config.seldef.len_size c < dimindex α →
      word_and (tag_mask c) w = word_slice (dimindex α - data_to_word.recordtype.config.seldef.len_size c - 1) 2 w := by replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 2 < dimindex (:α) ∧ k < 2 ** (dimindex (:α) − (c.len_size + 2)) ⇒
  tag_mask c && n2w (make_header c k n) = n2w (4 * k) -/
theorem make_header_tag_mask {α : Type} [Nonempty α] (c : config) (k : Nat) (n : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α ∧
          k < (2 : Nat) ^ (dimindex α - (data_to_word.recordtype.config.seldef.len_size c + (2 : Nat))) →
      (word_and (tag_mask c) (n2w (make_header c k n)) : word α) = n2w ((4 : Nat) * k) := by replayed

/- HOL4: BIT 1 (4 * x + 3) -/
theorem header_bit1 (x : Nat) : BIT 1 (4 * x + 3) := by
  hol4 ⟨⟩ (simp_ [bit.BIT_def, bit.BITS_THM]
  \\ once_rewrite_tac [DECIDE (4*x+3=(2*x)*2+3)]
  \\ simp_ [arithmetic.ADD_DIV_ADD_DIV])

/- HOL4: BIT 1 (4 * a + (4 * b + 3)) -/
theorem header_bit1_right (a : Nat) (b : Nat) : BIT 1 (4 * a + (4 * b + 3)) := by
  hol4 ⟨⟩ (once_rewrite_tac [DECIDE (4*a+(4*b+3)=4*(a+b)+3)]
  \\ simp_ [header_bit1])

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 2 < dimindex (:α) ⇒ word_bit 1 (n2w (make_header c tag len)) -/
theorem header_word_bit1 {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α →
      word_bit 1 (n2w (make_header c tag len) : word α) := by replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 2 < dimindex (:α) ⇒ 2w && n2w (make_header c tag len) = 2w -/
theorem make_header_and_2 {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α →
      (word_and (n2w 2) (n2w (make_header c tag len)) : word α) = n2w 2 := by replayed

/- HOL4: encode_header c (4 * tag) n = SOME hd ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
  c.len_size + 2 < dimindex (:α) ⇒
  tag < dimword (:α) DIV 16 ∧ n2w hd && (tag_mask c ‖ 2w) = n2w (16 * tag + 2) -/
theorem encode_header_tag_mask {α : Type} [Nonempty α] (c : config) (tag : Nat) (n : Nat) (hd : Nat) :
    encode_header c ((4 : Nat) * tag) n = some hd ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α →
      tag < dimword α / (16 : Nat) ∧
        (word_and (n2w hd) (word_or (tag_mask c) (n2w 2)) : word α) = n2w ((16 : Nat) * tag + (2 : Nat)) := by replayed

/- HOL4: encode_header c (4 * tag) n = SOME hd ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
  c.len_size + 2 < dimindex (:α) ⇒
  tag < dimword (:α) DIV 16 ∧ (n2w hd && tag_mask c) ⋙ 3 = n2w (2 * tag) -/
theorem encode_header_tag_mask_lsr {α : Type} [Nonempty α] (c : config) (tag : Nat) (n : Nat) (hd : Nat) :
    encode_header c ((4 : Nat) * tag) n = some hd ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α →
      tag < dimword α / (16 : Nat) ∧ (word_lsr (word_and (n2w hd) (tag_mask c)) 3 : word α) = n2w ((2 : Nat) * tag) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag l,w)::rest) ∧ good_dimindex (:α) ⇒ tag < dimword (:α) DIV 4 -/
theorem memory_rel_tag_limit {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (l : List v) (w : word_loc α) (rest : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Block ts' tag l, w) :: rest) ∧ good_dimindex α → tag < dimword α / 4 := by
  hol4 ⟨⟩ (strip_tac
  \\ drule memory_rel_Block_IMP
  \\ fs []
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ imp_res_tac encode_header_tag_mask
  \\ fs [X_LT_DIV]
  \\ fs [memory_rel_def, heap_in_memory_store_def, encode_header_def, dimword_def, X_LT_DIV]
  \\ qpat_x_assum (16 * (4 * tag + 1) ≤ 2 ^ arch_width_bits c.arch_width) mp_tac
  \\ fs []
  \\ decide_tac)

/- HOL4: n < k DIV 4 ⇒ 2 * n < k -/
theorem LESS_DIV_4_IMP (n : Nat) (k : Nat) : n < k / 4 → 2 * n < k := by
  hol4 ⟨⟩ (fs [X_LT_DIV])

/- HOL4: BIT 0 (m * n) ⇔ BIT 0 m ∧ BIT 0 n -/
theorem MULT_BIT0 (m : Nat) (n : Nat) : BIT 0 (m * n) = (BIT 0 m ∧ BIT 0 n) := by
  hol4 ⟨⟩ (fs [bit.BIT0_ODD, ODD_MULT])

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' tag l,w)::rest) ∧ n < dimword (:α) DIV 4 ∧ ¬is_exn_tag n ∧
  good_dimindex (:α) ⇒
  ∃v. w = Word v ∧ (v = n2w (2 * n) ⇔ tag = n ∧ l = []) -/
theorem memory_rel_test_nil_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (l : List v) (w : word_loc α) (rest : List (v × word_loc α)) (n : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Block ts' tag l, w) :: rest) ∧
        n < dimword α / 4 ∧ ¬is_exn_tag n ∧ good_dimindex α →
      ∃ v, w = Word v ∧ (v = n2w (2 * n)) = (tag = n ∧ l = []) := by replayed

/- HOL4: encode_header c (4 * n) len = NONE ∧ memory_rel c be ts refs sp st m dm ((Block ts' tag l,w)::rest) ∧ len ≠ 0 ∧
  good_dimindex (:α) ⇒
  ¬(tag = n ∧ LENGTH l = len) -/
theorem memory_rel_test_none_eq {α : Type} [Nonempty α] (c : config) (n : Nat) (len : Nat) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (tag : Nat) (l : List v) (w : word_loc α) (rest : List (v × word_loc α)) :
    encode_header c (4 * n) len = none ∧
        memory_rel c be ts refs sp st m dm ((v.Block ts' tag l, w) :: rest) ∧ ¬len = 0 ∧ good_dimindex α →
      ¬(tag = n ∧ LENGTH l = len) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule memory_rel_Block_IMP
  \\ fs []
  \\ rw_ []
  \\ CCONTR_TAC
  \\ fs []
  \\ rw_ []
  \\ rfs [LENGTH_NIL, PULL_EXISTS])

/- HOL4: s + 2 < d ∧ t < 2 ** (d − (s + 2)) ⇒ 4 * t + 3 < 2 ** (d − s) -/
theorem header_remainder_bound (s : Nat) (d : Nat) (t : Nat) :
    s + 2 < d ∧ t < 2 ^ (d - (s + 2)) → 4 * t + 3 < 2 ^ (d - s) := by replayed

/- HOL4: 4 * t1 + 3 < p ∧ 4 * t2 + 3 < p ⇒ (l1 * p + 4 * t1 + 3 = l2 * p + 4 * t2 + 3 ⇔ t1 = t2 ∧ l1 = l2) -/
theorem header_unique (t1 : Nat) (p : Nat) (t2 : Nat) (l1 : Nat) (l2 : Nat) :
    4 * t1 + 3 < p ∧ 4 * t2 + 3 < p → (l1 * p + 4 * t1 + 3 = l2 * p + 4 * t2 + 3) = (t1 = t2 ∧ l1 = l2) := by
  hol4 ⟨⟩ (strip_tac
  \\ reverse eq_tac
  >- simp_ []
  \\ strip_tac
  \\ hol_have (l1*p+4*t1+3 = l1*p+(4*t1+3)) by_ decide_tac
  \\ hol_have (l2*p+4*t2+3 = l2*p+(4*t2+3)) by_ decide_tac
  \\ imp_res_tac arithmetic.DIVMOD_UNIQ
  \\ fs []
  \\ hol_have (4*t1+(l1*p+3)=4*t2+(l2*p+3)) by_ decide_tac
  \\ fs []
  \\ decide_tac)

/- HOL4: encode_header c t1 l1 = SOME w1 ∧ encode_header c t2 l2 = SOME w2 ∧ c.len_size + 2 < arch_width_bits c.arch_width ⇒
  (w1 = w2 ⇔ t1 = t2 ∧ l1 = l2) -/
theorem encode_header_EQ (c : config) (t1 : Nat) (l1 : Nat) (w1 : Nat) (t2 : Nat) (l2 : Nat) (w2 : Nat) :
    encode_header c t1 l1 = some w1 ∧
        encode_header c t2 l2 = some w2 ∧
          data_to_word.recordtype.config.seldef.len_size c + 2 <
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) →
      (w1 = w2) = (t1 = t2 ∧ l1 = l2) := by replayed

/- HOL4: encode_header c t l = SOME h ∧ c.len_size + 2 < arch_width_bits c.arch_width ⇒ h < 2 ** arch_width_bits c.arch_width -/
theorem encode_header_bound (c : config) (t : Nat) (l : Nat) (h : Nat) :
    encode_header c t l = some h ∧
        data_to_word.recordtype.config.seldef.len_size c + 2 <
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) →
      h < 2 ^ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) := by replayed

/- HOL4: encode_header c t1 l1 = SOME w1 ∧ encode_header c t2 l2 = SOME w2 ∧ c.len_size + 2 < arch_width_bits c.arch_width ∧
  arch_width_bits c.arch_width = dimindex (:α) ⇒
  (n2w w1 = n2w w2 ⇔ t1 = t2 ∧ l1 = l2) -/
theorem encode_header_word_eq {α : Type} [Nonempty α] (c : config) (t1 : Nat) (l1 : Nat) (w1 : Nat) (t2 : Nat) (l2 : Nat) (w2 : Nat) :
    encode_header c t1 l1 = some w1 ∧
        encode_header c t2 l2 = some w2 ∧
          data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) <
              arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) ∧
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      ((n2w w1 : word α) = n2w w2) = (t1 = t2 ∧ l1 = l2) := by replayed

/- HOL4: 5 ≤ k ⇒ ∀i. i ≤ 4 ⇒ (BIT i (n * 2 ** k + b) ⇔ BIT i b) -/
theorem low_header_bits (k : Nat) (n : Nat) (b : Nat) :
    5 ≤ k → ∀ (i : Nat), i ≤ 4 → BIT i (n * 2 ^ k + b) = BIT i b := by replayed

/- HOL4: 5 ≤ k ⇒ BIT 3 (n * 2 ** k + 11) ∧ ¬BIT 2 (n * 2 ** k + 11) ∧ ¬BIT 4 (n * 2 ** k + 11) -/
theorem header_11_bits (k : Nat) (n : Nat) :
    5 ≤ k → BIT 3 (n * 2 ^ k + 11) ∧ ¬BIT 2 (n * 2 ^ k + 11) ∧ ¬BIT 4 (n * 2 ^ k + 11) := by replayed

/- HOL4: 5 ≤ k ⇒ ∀i. i ≤ 4 ⇒ (BIT i (2 ** k + b) ⇔ BIT i b) -/
theorem low_header_one_bits (k : Nat) (b : Nat) : 5 ≤ k → ∀ (i : Nat), i ≤ 4 → BIT i (2 ^ k + b) = BIT i b := by replayed

/- HOL4: 6 ≤ k ⇒ ∀i. i ≤ 5 ⇒ (BIT i (2 ** k + b) ⇔ BIT i b) -/
theorem low_header_one_six_bits (k : Nat) (b : Nat) :
    6 ≤ k → ∀ (i : Nat), i ≤ 5 → BIT i (2 ^ k + b) = BIT i b := by replayed

/- HOL4: ¬BIT 3 (16 * t + 3) -/
theorem bit3_16 (t : Nat) : ¬BIT 3 (16 * t + 3) := by
  hol4 ⟨⟩ (rewrite_tac [bit.BIT_def]
  \\ with_thm bit.BITS_SUM2 (qspecl_then [3, 3, t, 3] mp_tac)
  \\ simp_ [])

/- HOL4: 5 ≤ k ⇒ ¬BIT 3 (16 * t + (n * 2 ** k + 3)) -/
theorem block_header_bit3 (k : Nat) (t : Nat) (n : Nat) : 5 ≤ k → ¬BIT 3 (16 * t + (n * 2 ^ k + 3)) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (16 * t + (n * 2 ^ k + 3) = n * 2 ^ k + (16 * t + 3)) by_ decide_tac
  \\ pop_assum rewrite_with
  \\ fs [low_header_bits, bit3_16])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧ lookup p refs = SOME (ValueArray vals) ∧
  good_dimindex (:α) ⇒
  ∃w a x.
    v = Word w ∧ w ' 0 ∧ word_bit 3 x ∧ ¬word_bit 2 x ∧ ¬word_bit 4 x ∧ get_real_simple_addr c st w = SOME a ∧
    get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧ decode_length c x = n2w (LENGTH vals) ∧
    LENGTH vals < 2 ** (dimindex (:α) − 4) -/
theorem memory_rel_ValueArray_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (vals : List dataSem.v) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) ∧
        lookup p refs = some (ValueArray vals) ∧ good_dimindex α →
      ∃ w a x,
        v = Word w ∧
          fcp_index w 0 ∧
            word_bit 3 x ∧
              ¬word_bit 2 x ∧
                ¬word_bit 4 x ∧
                  get_real_simple_addr c st w = some a ∧
                    get_real_addr c st w = some a ∧
                      m a = Word x ∧ IN a dm ∧ decode_length c x = n2w (LENGTH vals) ∧ LENGTH vals < 2 ^ (dimindex α - 4) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((copy_source,v)::vars) ∧ word_copy_source refs copy_source copy_values ∧
  good_dimindex (:α) ⇒
  ∃w. v = Word w ∧ LENGTH copy_values < dimword (:α) DIV 16 ∧ (copy_values ≠ [] ⇒ ∃a. get_real_addr c st w = SOME a) -/
theorem memory_rel_copy_source_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (copy_source : v) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (copy_values : List dataSem.v) :
    memory_rel c be ts refs sp st m dm ((copy_source, v) :: vars) ∧
        word_copy_source refs copy_source copy_values ∧ good_dimindex α →
      ∃ w, v = Word w ∧ LENGTH copy_values < dimword α / 16 ∧ (¬copy_values = [] → ∃ a, get_real_addr c st w = some a) := by replayed

/- HOL4: lookup p refs = SOME (Thunk ev x) ∧ blocks_unique ts (all_vs refs (RefPtr bl p::MAP FST vars)) ⇒
  blocks_unique ts (all_vs refs (x::MAP FST vars)) -/
theorem blocks_unique_Thunk {α : Type} [Nonempty α] (p : Nat) (refs : spt (ref v)) (ev : thunk_mode) (x : v) (ts : Nat) (bl : Prop) (vars : List (v × α)) :
    lookup p refs = some (bvlSem.Thunk ev x) ∧ blocks_unique ts (all_vs refs (v.RefPtr bl p :: MAP Prod.fst vars)) →
      blocks_unique ts (all_vs refs (x :: MAP Prod.fst vars)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ imp_res_tac MEM_v_all_vs_split
  \\ gvs []
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: lookup p refs = SOME (Thunk ev v') ∧ blocks_unique ts (all_vs refs (RefPtr F p::MAP FST vars)) ⇒
  blocks_unique ts (all_vs refs (v'::RefPtr F p::MAP FST vars)) -/
theorem blocks_unique_Thunk2 {α : Type} [Nonempty α] (p : Nat) (refs : spt (ref v)) (ev : thunk_mode) (v' : v) (ts : Nat) (vars : List (v × α)) :
    lookup p refs = some (bvlSem.Thunk ev v') ∧ blocks_unique ts (all_vs refs (v.RefPtr False p :: MAP Prod.fst vars)) →
      blocks_unique ts (all_vs refs (v' :: v.RefPtr False p :: MAP Prod.fst vars)) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule_all blocks_unique_Thunk
  \\ simp_ []
  \\ simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ imp_res_tac MEM_v_all_vs_split2
  \\ gvs [v_all_vs_def]
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: good_dimindex (:α) ∧ ¬word_bit 3 header ⇒ header && 60w ≠ 24w ∧ header && 60w ≠ 56w -/
theorem block_header_not_thunk {α : Type} [Nonempty α] (header : word α) :
    good_dimindex α ∧ ¬word_bit 3 header → ¬word_and header (n2w 60) = n2w 24 ∧ ¬word_and header (n2w 60) = n2w 56 := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (3 < dimindex (α)) by_ fs [misc.good_dimindex_def]
  \\ gvs [word_bit_def]
  \\ simp_ [fcp.CART_EQ, PULL_EXISTS]
  \\ qexistsl_tac [3, 3]
  \\ simp_ [word_and_def, fcp.FCP_BETA, word_index, bit.BIT_def, bit.BITS_THM])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧ lookup p refs = SOME (Thunk ev z) ∧ good_dimindex (:α) ⇒
  ¬bl ∧ ev = Evaluated ∧
  (∀w. v = Word w ∧ w ' 0 ⇒
       memory_rel c be ts refs sp st m dm ((z,v)::vars) ∧
       ∃a x.
         get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧ x && 60w ≠ n2w ((0 + 6) * 4) ∧
         x && 60w ≠ n2w ((8 + 6) * 4)) ∨
  ∃w a x.
    v = Word w ∧ w ' 0 ∧ word_bit 3 x ∧ ¬word_bit 2 x ∧ word_bit 4 x ∧ get_real_simple_addr c st w = SOME a ∧
    get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧ a + bytes_in_word ∈ dm ∧ decode_length c x = 1w ∧
    (word_bit 5 x ⇔ ev = Evaluated) ∧
    memory_rel c be ts refs sp st m dm ((z,m (a + bytes_in_word))::(RefPtr bl p,v)::vars) -/
theorem memory_rel_Thunk_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (ev : thunk_mode) (z : dataSem.v) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) ∧
        lookup p refs = some (bvlSem.Thunk ev z) ∧ good_dimindex α →
      (¬bl ∧
          ev = Evaluated ∧
            ∀ (w : word α),
              v = Word w ∧ fcp_index w 0 →
                memory_rel c be ts refs sp st m dm ((z, v) :: vars) ∧
                  ∃ a x,
                    get_real_addr c st w = some a ∧
                      m a = Word x ∧
                        IN a dm ∧ ¬word_and x (n2w 60) = n2w ((0 + 6) * 4) ∧ ¬word_and x (n2w 60) = n2w ((8 + 6) * 4)) ∨
        ∃ w a x,
          v = Word w ∧
            fcp_index w 0 ∧
              word_bit 3 x ∧
                ¬word_bit 2 x ∧
                  word_bit 4 x ∧
                    get_real_simple_addr c st w = some a ∧
                      get_real_addr c st w = some a ∧
                        m a = Word x ∧
                          IN a dm ∧
                            IN (word_add a bytes_in_word) dm ∧
                              decode_length c x = n2w 1 ∧
                                word_bit 5 x = (ev = Evaluated) ∧
                                  memory_rel c be ts refs sp st m dm
                                    ((z, m (word_add a bytes_in_word)) :: (dataSem.v.RefPtr bl p, v) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,w)::vars) ∧ ((∃l1 l2. w = Loc l1 l2) ∨ ∃w1. w = Word w1 ∧ ¬w1 ' 0) ∧
  lookup p refs = SOME (Thunk ev z) ∧ good_dimindex (:α) ⇒
  ev = Evaluated ∧ memory_rel c be ts refs sp st m dm ((z,w)::vars) -/
theorem memory_rel_Thunk_inlined {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (w : word_loc α) (vars : List (v × word_loc α)) (ev : thunk_mode) (z : v) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p, w) :: vars) ∧
        ((∃ l1 l2, w = Loc l1 l2) ∨ ∃ w1, w = Word w1 ∧ ¬fcp_index w1 0) ∧
          lookup p refs = some (bvlSem.Thunk ev z) ∧ good_dimindex α →
      ev = Evaluated ∧ memory_rel c be ts refs sp st m dm ((z, w) :: vars) := by replayed

/- HOL4: good_dimindex (:α) ∧ w ≠ v ∧ byte_align w = byte_align v ∧ get_byte w s be = x ⇒ get_byte w (set_byte v b s be) be = x -/
theorem get_byte_set_byte_alt {α : Type} [Nonempty α] (w : word α) (v : word α) (s : word α) (be : Prop) (x : word (Fin 8)) (b : word (Fin 8)) :
    good_dimindex α ∧ ¬w = v ∧ byte_align w = byte_align v ∧ get_byte w s be = x → get_byte w (set_byte v b s be) be = x := by
  hol4 ⟨⟩ (rw_ []
  \\ rpt_drule misc.get_byte_set_byte_diff
  \\ fs [])

/- HOL4: ∀zs t.
    i < LENGTH zs ∧ i < 2 ** k ∧ 2 ** k = dimindex (:α) DIV 8 ∧ good_dimindex (:α) ⇒
    get_byte (n2w i) (bytes_to_word (2 ** k) 0w zs t be) be = zs❲i❳ -/
theorem get_byte_bytes_to_word {α : Type} [Nonempty α] (i : Nat) (k : Nat) (be : Prop) (zs : List (word (Fin 8))) (t : word α) :
    i < LENGTH zs ∧ i < 2 ^ k ∧ 2 ^ k = dimindex α / 8 ∧ good_dimindex α →
      get_byte (n2w i) (bytes_to_word (2 ^ k) (n2w 0) zs t be) be = EL i zs := by replayed

/- HOL4: k MOD n = 0 ∧ x MOD n = t ∧ 0 < k ∧ 0 < n ∧ n ≤ k ⇒ x MOD k MOD n = t -/
theorem MOD_MULT_MOD_LEMMA (k : Nat) (n : Nat) (x : Nat) (t : Nat) :
    k % n = 0 ∧ x % n = t ∧ 0 < k ∧ 0 < n ∧ n ≤ k → x % k % n = t := by
  hol4 ⟨⟩ (rw_ []
  \\ drule DIVISION
  \\ disch_then (qspecl_then [k] mp_tac)
  \\ strip_tac
  \\ qpat_x_assum (_ = _) rewrite_with
  \\ fs []
  \\ Cases_on (0 < k / n)
  \\ fs [MOD_MULT_MOD]
  \\ fs [DIV_EQ_X]
  \\ rfs [DIV_EQ_X])

/- HOL4: good_dimindex (:α) ⇒ w2n (a' + byte_align a) MOD (dimindex (:α) DIV 8) = w2n a' MOD (dimindex (:α) DIV 8) -/
theorem w2n_add_byte_align_lemma {α : Type} [Nonempty α] (a' : word α) (a : word α) :
    good_dimindex α → w2n (word_add a' (byte_align a)) % (dimindex α / 8) = w2n a' % (dimindex α / 8) := by replayed

/- HOL4: good_dimindex (:α) ⇒ get_byte (a' + byte_align a) w be = get_byte a' w be -/
theorem get_byte_byte_align {α : Type} [Nonempty α] (a' : word α) (a : word α) (w : word α) (be : Prop) :
    good_dimindex α → get_byte (word_add a' (byte_align a)) w be = get_byte a' w be := by
  hol4 ⟨⟩ (fs [get_byte_def]
  \\ rw_ []
  \\ rpt AP_TERM_TAC
  \\ fs [byte_index_def, w2n_add_byte_align_lemma])

/- HOL4: good_dimindex (:α) ∧ a = byte_align a + a' ⇒ get_byte a w be = get_byte a' w be -/
theorem get_byte_eq {α : Type} [Nonempty α] (a : word α) (a' : word α) (w : word α) (be : Prop) :
    good_dimindex α ∧ a = word_add (byte_align a) a' → get_byte a w be = get_byte a' w be := by replayed

/- HOL4: ∀ws b1 b2.
    (∀n. n < LENGTH ws * (dimindex (:α) DIV 8) ⇒ n < LENGTH b1 ∧ n < LENGTH b2 ∧ b1❲n❳ = b2❲n❳) ⇒
    write_bytes b1 ws be = write_bytes b2 ws be -/
theorem write_bytes_same {α : Type} [Nonempty α] (be : Prop) (ws : List (word α)) (b1 : List (word (Fin 8))) (b2 : List (word (Fin 8))) :
    (∀ (n : Nat), n < LENGTH ws * (dimindex α / 8) → n < LENGTH b1 ∧ n < LENGTH b2 ∧ EL n b1 = EL n b2) →
      write_bytes b1 ws be = write_bytes b2 ws be := by replayed

/- HOL4: i < LENGTH ls ∧ i < 2 ** k ∧ 2 ** k = dimindex (:α) DIV 8 ∧ good_dimindex (:α) ⇒
  set_byte (n2w i) b (bytes_to_word (2 ** k) 0w ls t be) be = bytes_to_word (2 ** k) 0w ls❲i ↦ b❳ t be -/
theorem set_byte_bytes_to_word {α : Type} [Nonempty α] (i : Nat) (ls : List (word (Fin 8))) (k : Nat) (b : word (Fin 8)) (t : word α) (be : Prop) :
    i < LENGTH ls ∧ i < 2 ^ k ∧ 2 ^ k = dimindex α / 8 ∧ good_dimindex α →
      set_byte (n2w i) b (bytes_to_word (2 ^ k) (n2w 0) ls t be) be = bytes_to_word (2 ^ k) (n2w 0) (LUPDATE b i ls) t be := by replayed

/- HOL4: 0 < d ⇒ x < d * ((x + SUC y) DIV d + 2) -/
theorem split_byte_words_bound (d : Nat) (x : Nat) (y : Nat) : 0 < d → x < d * ((x + Nat.succ y) / d + 2) := by replayed

/- HOL4: heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧ heap = ha ++ [Bytes be fl bs ws] ++ hb ∧ i < LENGTH bs ∧
  ad = curr + bytes_in_word + n2w i + bytes_in_word * n2w (heap_length ha) ∧ FLOOKUP s CurrHeap = SOME (Word curr) ∧
  m (byte_align ad) = Word w ∧ good_dimindex (:α) ⇒
  heap_in_memory_store (ha ++ [Bytes be fl bs❲i ↦ b❳ ws] ++ hb) a sp sp1 gens c s
    m⦇byte_align ad ↦ Word (set_byte ad b w be)⦈ dm limit -/
theorem heap_in_memory_store_UpdateByte {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (c : config) (s : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (limit : Nat) (ha : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (fl : Prop) (bs : List (word (Fin 8))) (ws : List (word α)) (hb : List (heap_element (word_loc α) (tag × List (word_loc α)))) (i : Nat) (ad : word α) (curr : word α) (w : word α) (b : word (Fin 8)) :
    heap_in_memory_store heap a sp sp1 gens c s m dm limit ∧
        heap = APPEND (APPEND ha [Bytes be fl bs ws]) hb ∧
          i < LENGTH bs ∧
            ad =
                word_add (word_add (word_add curr bytes_in_word) (n2w i))
                  (word_mul bytes_in_word (n2w (heap_length ha))) ∧
              FLOOKUP s CurrHeap = some (Word curr) ∧ m (byte_align ad) = Word w ∧ good_dimindex α →
      heap_in_memory_store (APPEND (APPEND ha [Bytes be fl (LUPDATE b i bs) ws]) hb) a sp sp1 gens c s
        (UPDATE (byte_align ad) (Word (set_byte ad b w be)) m) dm limit := by replayed

/- HOL4: a < dimword (:α) ∧ t < 2 ** k ∧ a * 2 ** k + t < dimword (:α) ⇒ n2w (a * 2 ** k + t) ⋙ k = n2w a -/
theorem word_header_lsr {α : Type} [Nonempty α] (a : Nat) (t : Nat) (k : Nat) :
    a < dimword α ∧ t < (2 : Nat) ^ k ∧ a * (2 : Nat) ^ k + t < dimword α →
      (word_lsr (n2w (a * (2 : Nat) ^ k + t)) k : word α) = n2w a := by
  hol4 ⟨⟩ (strip_tac
  \\ rewrite_tac [GSYM w2n_11, w2n_lsr, w2n_n2w]
  \\ fs [arithmetic.LESS_MOD, arithmetic.ADD_DIV_ADD_DIV, arithmetic.LESS_DIV_EQ_ZERO]
  \\ once_rewrite_tac [ADD_COMM]
  \\ simp_ [arithmetic.ADD_DIV_ADD_DIV, arithmetic.LESS_DIV_EQ_ZERO])

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  make_byte_header c fl len = (len + 2 ** shift (dimindex (:α))) * 2 ** (dimindex (:α) − c.len_size − shift (dimindex (:α))) + if fl then 7 else 23 -/
theorem byte_header_formula {α : Type} [Nonempty α] (c : config) (fl : Prop) (len : Nat) :
    good_dimindex α ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      make_byte_header c fl len =
        (len + 2 ^ word_shift (dimindex α)) *
            2 ^ (dimindex α - data_to_word.recordtype.config.seldef.len_size c - word_shift (dimindex α)) +
          if fl then 7 else 23 := by
  hol4 ⟨⟩ (Cases_on (c.arch_width)
  \\ fs [misc.good_dimindex_def, asm.arch_width_bits_def, backend_common.word_shift_def, make_byte_header_def])

/- HOL4: u ≤ d ⇒ 2 ** d = 2 ** u * 2 ** (d − u) -/
theorem byte_header_pow_split (u : Nat) (d : Nat) : u ≤ d → 2 ^ d = 2 ^ u * 2 ^ (d - u) := by replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧
  len + 2 ** shift (dimindex (:α)) < 2 ** (c.len_size + shift (dimindex (:α))) ⇒
  n2w (make_byte_header c fl len) ⋙ (dimindex (:α) − c.len_size − shift (dimindex (:α))) = n2w (len + 2 ** shift (dimindex (:α))) -/
theorem byte_header_shift {α : Type} [Nonempty α] (c : config) (len : Nat) (fl : Prop) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α ∧
            len + (2 : Nat) ^ word_shift (dimindex α) <
              (2 : Nat) ^ (data_to_word.recordtype.config.seldef.len_size c + word_shift (dimindex α)) →
      (word_lsr (n2w (make_byte_header c fl len))
            (dimindex α - data_to_word.recordtype.config.seldef.len_size c - word_shift (dimindex α)) :
          word α) =
        n2w (len + (2 : Nat) ^ word_shift (dimindex α)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧ lookup p refs = SOME (ByteArray fl vals) ∧
  good_dimindex (:α) ⇒
  ∃w a x l.
    v = Word w ∧ w ' 0 ∧ n2w (make_byte_header c fl (LENGTH vals)) = x ∧ ¬word_bit 3 x ∧ (word_bit 4 x ⇔ ¬fl) ∧
    word_bit 2 x ∧ get_real_simple_addr c st w = SOME a ∧ get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧
    (∀i. i < LENGTH vals ⇒ mem_load_byte_aux m dm be (a + bytes_in_word + n2w i) = SOME vals❲i❳) ∧
    (∀i w.
       i < LENGTH vals ⇒
       (let
          addr = a + bytes_in_word + n2w i
        in
          memory_rel c be ts (insert p (ByteArray fl vals❲i ↦ w❳) refs) sp st
            m⦇byte_align addr ↦ Word (set_byte addr w (theWord (m (byte_align addr))) be)⦈ dm ((RefPtr bl p,v)::vars))) ∧
    if dimindex (:α) = 32 then
      LENGTH vals + 4 < 2 ** (dimindex (:α) − 5) ∧ x ⋙ (dimindex (:α) − c.len_size − 2) = n2w (LENGTH vals + 4)
    else LENGTH vals + 8 < 2 ** (dimindex (:α) − 5) ∧ x ⋙ (dimindex (:α) − c.len_size − 3) = n2w (LENGTH vals + 8) -/
theorem memory_rel_ByteArray_IMP {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (fl : Prop) (vals : List (word (Fin (8 : Nat)))) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) ∧
        lookup p refs = some (bvlSem.ByteArray fl vals) ∧ good_dimindex α →
      ∃ (w : word α),
        ∃ (a : word α),
          ∃ (x : word α),
            ∃ (l : β),
              v = Word w ∧
                fcp_index w (0 : Nat) ∧
                  n2w (make_byte_header c fl (LENGTH vals)) = x ∧
                    ¬word_bit (3 : Nat) x ∧
                      word_bit (4 : Nat) x = ¬fl ∧
                        word_bit (2 : Nat) x ∧
                          get_real_simple_addr c st w = some a ∧
                            get_real_addr c st w = some a ∧
                              m a = Word x ∧
                                IN a dm ∧
                                  (∀ (i : Nat),
                                      i < LENGTH vals →
                                        mem_load_byte_aux m dm be (word_add (word_add a bytes_in_word) (n2w i)) =
                                          some (EL i vals)) ∧
                                    (∀ (i : Nat) (w : word (Fin (8 : Nat))),
                                        i < LENGTH vals →
                                          let addr := word_add (word_add a bytes_in_word) (n2w i);
                                          memory_rel c be ts
                                            (sptree.insert p (bvlSem.ByteArray fl (LUPDATE w i vals)) refs) sp st
                                            (UPDATE (byte_align addr)
                                              (Word (set_byte addr w (theWord (m (byte_align addr))) be)) m)
                                            dm ((dataSem.v.RefPtr bl p, v) :: vars)) ∧
                                      if dimindex α = (32 : Nat) then
                                        LENGTH vals + ((4 : Nat) : Nat) <
                                            ((2 : Nat) : Nat) ^ (dimindex α - ((5 : Nat) : Nat)) ∧
                                          word_lsr x
                                              (dimindex α - data_to_word.recordtype.config.seldef.len_size c -
                                                ((2 : Nat) : Nat)) =
                                            n2w (LENGTH vals + ((4 : Nat) : Nat))
                                      else
                                        LENGTH vals + ((8 : Nat) : Nat) <
                                            ((2 : Nat) : Nat) ^ (dimindex α - ((5 : Nat) : Nat)) ∧
                                          word_lsr x
                                              (dimindex α - data_to_word.recordtype.config.seldef.len_size c -
                                                ((3 : Nat) : Nat)) =
                                            n2w (LENGTH vals + ((8 : Nat) : Nat)) := by
  rintro ⟨⟨heap, limit, start, free, extra, gens, hm, hinv, hlim, hsp⟩, href, hd⟩
  rw [word_ml_inv] at hinv
  obtain ⟨roots, habs, hrel⟩ := hinv
  change abs_ml_inv c (dataSem.v.RefPtr bl p :: MAP Prod.fst vars) refs _ limit ts at habs
  obtain ⟨rest, ha, hb, ws, hr, he, hw, _⟩ :=
    update_byte_ref_thm c bl p _ refs roots heap be start free extra gens limit ts fl vals vals
      ⟨habs, href, rfl⟩
  have hv : v = Word (get_addr c (heap_length ha) (Word (n2w 0))) := by
    rw [hr] at hrel
    simp only [MAP, List.map_cons, LIST_REL, word_addr] at hrel
    exact hrel.1.symm
  have hstore0 := hm
  obtain ⟨hsize, _, _, _, harch, hlen, _, _, curr, other, hal, _, hc, _, _, _, _, _, _, _, hmem⟩ := hm
  have hlook : heap_lookup (heap_length ha) heap = some (Bytes be fl vals ws) := by
    rw [he, show APPEND (APPEND ha [Bytes be fl vals ws]) hb =
        APPEND ha (Bytes be fl vals ws :: hb) by simp [APPEND], heap_lookup_heap_length]
    rfl
  obtain ⟨hsimple, hreal⟩ := get_real_addr_get_addr heap c _ _ st curr (Word (n2w 0)) ⟨hsize, hlook, hc, hd⟩
  rw [word_mul, BitVec.mul_comm] at hsimple hreal
  let a := word_add curr (word_mul bytes_in_word (n2w (heap_length ha)))
  let x : word α := n2w (make_byte_header c fl (LENGTH vals))
  have hel : Aux.M18PartK.within (word_el a (Bytes be fl vals ws) c) (fun2set (m, dm)) := by
    rw [he, show APPEND (APPEND ha [Bytes be fl vals ws]) hb =
        APPEND ha (Bytes be fl vals ws :: hb) by simp [APPEND], word_heap_APPEND, word_heap] at hmem
    have hfull := Aux.M18PartK.parts ⟨_, fun _ h => h, hmem⟩
    exact (Aux.M18PartK.parts (Aux.M18PartK.parts hfull.1).2).1
  obtain ⟨hhead, hdom, hwords, hbound⟩ := Aux.M18PartK.byte_element hel
  have hloads : ∀ i, i < LENGTH vals →
      mem_load_byte_aux m dm be (word_add (word_add a bytes_in_word) (n2w i)) = some (EL i vals) := by
    have ha' : byte_aligned a := Aux.M18PartK.aligned_step hd curr hal _
    have hwidth : 2 ^ word_shift (dimindex α) = dimindex α / 8 := by
      rcases hd with h | h <;> rw [h] <;> decide
    refine Aux.M18PartK.read_bytes hd ?_ ?_ _ (Aux.M18PartK.aligned_next hd a ha') _ ws ?_ hwords
    · intro i zs t hi hk
      simpa only [hwidth] using get_byte_bytes_to_word i (word_shift (dimindex α)) be zs t
        ⟨hi, hwidth.symm ▸ hk, hwidth, hd⟩
    · exact fun a b w heq => get_byte_eq a b w be ⟨hd, heq⟩
    · rw [hw]
      have hpos : 0 < dimindex α / 8 := by unfold good_dimindex at hd; omega
      exact (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
  have hk : word_shift (dimindex α) ≤ 3 := by unfold word_shift; split <;> decide
  have hbits : ¬word_bit 3 x ∧ word_bit 4 x = ¬fl := by
    unfold x
    rw [byte_header_formula c fl _ ⟨hd, harch⟩]
    exact Aux.M18PartK.header_bits hd fl _ _ (by omega)
  refine ⟨_, a, x, Classical.choice (inferInstance : Nonempty β), hv, ?_, rfl, hbits.1, hbits.2,
    byte_header_bit_2 c fl _ ⟨by omega, harch⟩, hsimple, hreal, hhead, hdom, hloads, ?_, ?_⟩
  · have hpos : 0 < dimindex α := by unfold good_dimindex at hd; omega
    simp [get_addr, get_lowerbits, fcp_index, word_or, n2w, hpos]
  · intro i b hi
    obtain ⟨rest', ha', hb', ws', hr', he', _, habs'⟩ :=
      update_byte_ref_thm c bl p _ refs roots heap be start free extra gens limit ts fl vals
        (LUPDATE b i vals) ⟨habs, href, Aux.M18PartK.update_length vals i b⟩
    have heqlen : heap_length ha = heap_length ha' := by
      rw [hr] at hr'
      exact (heap_address.Pointer.inj (List.cons.inj hr').1).1
    let ad := word_add (word_add a bytes_in_word) (n2w i)
    have had : ad = word_add (word_add (word_add curr bytes_in_word) (n2w i))
        (word_mul bytes_in_word (n2w (heap_length ha'))) := by
      rw [← heqlen]
      exact Aux.M18PartK.offset_order _ _ _ _
    have hstore := heap_in_memory_store_UpdateByte heap start free extra gens c st m dm limit
      ha' be fl vals ws' hb' i ad curr (theWord (m (byte_align ad))) b
      ⟨hstore0, he', hi, had, hc, Aux.M18PartK.load_is_word (hloads i hi), hd⟩
    refine ⟨_, limit, start, free, extra, gens, hstore, ?_, hlim, hsp⟩
    rw [word_ml_inv]
    exact ⟨roots, habs', hrel⟩
  · have hshift := byte_header_shift c (LENGTH vals) fl ⟨hd, harch, hlen, hbound⟩
    have hlt : LENGTH vals + 2 ^ word_shift (dimindex α) < 2 ^ (dimindex α - 5) :=
      Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) (by omega))
    split
    · rename_i h
      rw [show word_shift (dimindex α) = 2 from if_pos h] at hlt hshift
      exact ⟨hlt, hshift⟩
    · rename_i h
      rw [show word_shift (dimindex α) = 3 from if_neg h] at hlt hshift
      exact ⟨hlt, hshift⟩

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ⇒ ∃res. lookup p refs = SOME res -/
theorem memory_rel_RefPtr_IMP_lemma {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) → ∃ res, lookup p refs = some res := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr T p,v)::vars) ∧ lookup p refs = SOME (MutBlock tg fin ls cv rs) ⇒ F -/
theorem memory_rel_MutBlock_IMP_F {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (tg : Nat) (fin : Prop) (ls : List dataSem.v) (cv : dataSem.v) (rs : List dataSem.v) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr True p, v) :: vars) ∧
        lookup p refs = some (MutBlock tg fin ls cv rs) →
      False := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr T p,v)::vars) ∧ good_dimindex (:α) ⇒
  ∃w a x.
    v = Word w ∧ w ' 0 ∧ (word_bit 3 x ⇔ ¬word_bit 2 x) ∧ get_real_addr c st w = SOME a ∧
    get_real_simple_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm -/
theorem memory_rel_RefPtr_T_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr True p, v) :: vars) ∧ good_dimindex α →
      ∃ w a x,
        v = Word w ∧
          fcp_index w 0 ∧
            word_bit 3 x = ¬word_bit 2 x ∧
              get_real_addr c st w = some a ∧ get_real_simple_addr c st w = some a ∧ m a = Word x ∧ IN a dm := by
  hol4 ⟨⟩ (rw_ []
  \\ drule memory_rel_RefPtr_IMP_lemma
  \\ rw_ []
  \\ gvs []
  \\ Cases_on res
  \\ gvs []
  >- (drule_all memory_rel_ValueArray_IMP
   \\ rw_ []
   \\ gvs [])
  >- (drule_all memory_rel_ByteArray_IMP
   \\ rw_ []
   \\ gvs [])
  >- (drule_all memory_rel_Thunk_IMP
   \\ rw_ []
   \\ gvs [])
  \\ drule_all memory_rel_MutBlock_IMP_F
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧ good_dimindex (:α) ∧
  (∀t a. lookup p refs ≠ SOME (Thunk t a)) ∧ (∀tg fin l cv rs. lookup p refs ≠ SOME (MutBlock tg fin l cv rs)) ⇒
  ∃w a x.
    v = Word w ∧ w ' 0 ∧ (word_bit 3 x ⇔ ¬word_bit 2 x) ∧ get_real_addr c st w = SOME a ∧
    get_real_simple_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm -/
theorem memory_rel_RefPtr_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    (memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) ∧
        good_dimindex α ∧
          (∀ (t : thunk_mode) (a : dataSem.v), ¬lookup p refs = some (bvlSem.Thunk t a)) ∧
            ∀ (tg : Nat) (fin : Prop) (l : List dataSem.v) (cv : dataSem.v) (rs : List dataSem.v),
              ¬lookup p refs = some (MutBlock tg fin l cv rs)) →
      ∃ w a x,
        v = Word w ∧
          fcp_index w 0 ∧
            word_bit 3 x = ¬word_bit 2 x ∧
              get_real_addr c st w = some a ∧ get_real_simple_addr c st w = some a ∧ m a = Word x ∧ IN a dm := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧ good_dimindex (:α) ⇒
  ∃r. lookup p refs = SOME r ∧
      case r of
        ValueArray v11 =>
          ∃w a x.
            v = Word w ∧ w ' 0 ∧ (word_bit 3 x ⇔ ¬word_bit 2 x) ∧ get_real_addr c st w = SOME a ∧
            get_real_simple_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm
      | ByteArray v12 v13 =>
        ∃w a x.
          v = Word w ∧ w ' 0 ∧ (word_bit 3 x ⇔ ¬word_bit 2 x) ∧ get_real_addr c st w = SOME a ∧
          get_real_simple_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm
      | Thunk Evaluated x =>
        ∀w. v = Word w ∧ w ' 0 ⇒
            ∃a x. get_real_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm ∧ x && 60w ≠ n2w ((0 + 6) * 4)
      | Thunk NotEvaluated x =>
        ∃w a x.
          v = Word w ∧ w ' 0 ∧ (word_bit 3 x ⇔ ¬word_bit 2 x) ∧ get_real_addr c st w = SOME a ∧
          get_real_simple_addr c st w = SOME a ∧ m a = Word x ∧ a ∈ dm
      | MutBlock v16 v17 v18 v19 v20 => T -/
theorem memory_rel_RefPtr_gen_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl p, v) :: vars) ∧ good_dimindex α →
      ∃ r,
        lookup p refs = some r ∧
          match r with
          | .Thunk v14 _ =>
            (match v14 with
            | .Evaluated =>
              ∀ (w : word α),
                v = Word w ∧ fcp_index w 0 →
                  ∃ a x, get_real_addr c st w = some a ∧ m a = Word x ∧ IN a dm ∧ ¬word_and x (n2w 60) = n2w ((0 + 6) * 4)
            | .NotEvaluated =>
              ∃ w a x,
                v = Word w ∧
                  fcp_index w 0 ∧
                    word_bit 3 x = ¬word_bit 2 x ∧
                      get_real_addr c st w = some a ∧ get_real_simple_addr c st w = some a ∧ m a = Word x ∧ IN a dm)
          | .MutBlock _ _ _ _ _ => True
          | _ =>
            ∃ w a x,
              v = Word w ∧
                fcp_index w 0 ∧
                  word_bit 3 x = ¬word_bit 2 x ∧
                    get_real_addr c st w = some a ∧ get_real_simple_addr c st w = some a ∧ m a = Word x ∧ IN a dm := by replayed_by_kernel

/- HOL4: 1w && Smallnum i = 0w -/
theorem Smallnum_bits {α : Type} [Nonempty α] (i : Int) : (word_and (n2w 1) (Smallnum i) : word α) = n2w 0 := by replayed

/- HOL4: good_dimindex (:α) ∧ memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ⇒
  ∃w. v = Word w ∧ (w ' 0 ⇔ ¬small_int (dimindex (:α)) i) -/
theorem memory_rel_any_Number_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    good_dimindex α ∧ memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) →
      ∃ w, v = Word w ∧ fcp_index w 0 = ¬small_int (dimindex α) i := by replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ⇒
  v = Word (Smallnum i) -/
theorem memory_rel_Number_IMP {α : Type} [Nonempty α] (i : Int) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    good_dimindex α ∧ small_int (dimindex α) i ∧ memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) →
      v = Word (Smallnum i) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ∧ ¬small_int (dimindex (:α)) i ∧ good_dimindex (:α) ⇒
  ∃ff w x a y.
    v = Word w ∧ w && 1w ≠ 0w ∧ get_real_addr c st w = SOME a ∧ a ∈ dm ∧ m a = Word x ∧ x && 8w ≠ 0w ∧ word_bit 2 x ∧
    word_bit 3 x ∧ (word_bit 4 x ⇔ i < 0) ∧
    (word_list (a + bytes_in_word) (MAP Word (n2mw (Num (ABS i)))) * ff) (fun2set (m,dm)) ∧ a + bytes_in_word ∈ dm ∧
    m (a + bytes_in_word) = Word (n2w (Num (ABS i))) ∧ (x && 16w = 0w ⇔ 0 ≤ i) ∧
    LENGTH (n2mw (Num (ABS i))) < 2 ** (dimindex (:α) − 4) ∧ LENGTH (n2mw (Num (ABS i))) < dimword (:α) ∧
    decode_length c x = n2w (LENGTH (n2mw (Num (ABS i)))) -/
theorem memory_rel_Number_bignum_IMP_ALT {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) ∧ ¬small_int (dimindex α) i ∧ good_dimindex α →
      ∃ (ff : (word α × word_loc α → Prop) → Prop),
        ∃ (w : word α),
          ∃ (x : word α),
            ∃ (a : word α),
              ∃ (y : β),
                v = Word w ∧
                  ¬word_and w (n2w (1 : Nat)) = n2w (0 : Nat) ∧
                    get_real_addr c st w = some a ∧
                      IN a dm ∧
                        m a = Word x ∧
                          ¬word_and x (n2w (8 : Nat)) = n2w (0 : Nat) ∧
                            word_bit (2 : Nat) x ∧
                              word_bit (3 : Nat) x ∧
                                word_bit (4 : Nat) x = (i < int_of_num (0 : Nat)) ∧
                                  STAR
                                      (word_list (word_add a bytes_in_word)
                                        (MAP (Word : word α → word_loc α) (n2mw (Num (ABS i)))))
                                      ff (fun2set (m, dm)) ∧
                                    IN (word_add a bytes_in_word) dm ∧
                                      m (word_add a bytes_in_word) = Word (n2w (Num (ABS i))) ∧
                                        (word_and x (n2w (16 : Nat)) = n2w (0 : Nat)) = (int_of_num (0 : Nat) ≤ i) ∧
                                          LENGTH (n2mw (Num (ABS i)) : List (word α)) <
                                              ((2 : Nat) : Nat) ^ (dimindex α - ((4 : Nat) : Nat)) ∧
                                            LENGTH (n2mw (Num (ABS i)) : List (word α)) < dimword α ∧
                                              decode_length c x = n2w (LENGTH (n2mw (Num (ABS i)) : List (word α))) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ∧ ¬small_int (dimindex (:α)) i ∧ good_dimindex (:α) ⇒
  ∃ff w x a y.
    v = Word w ∧ get_real_addr c st w = SOME a ∧
    IS_SOME (encode_header c (w2n (b2w (i < 0) ≪ 2 ‖ 3w)) (LENGTH (n2mw (Num (ABS i))))) ∧
    m a = Word (n2w (make_header c (w2n (b2w (i < 0) ≪ 2 ‖ 3w)) (LENGTH (n2mw (Num (ABS i)))))) -/
theorem memory_rel_Number_bignum_header {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) ∧ ¬small_int (dimindex α) i ∧ good_dimindex α →
      ∃ (ff : β),
        ∃ (w : word α),
          ∃ (x : γ),
            ∃ (a : word α),
              ∃ (y : δ),
                v = Word w ∧
                  get_real_addr c st w = some a ∧
                    IS_SOME
                        (encode_header c
                          (w2n (word_or (word_lsl (b2w (i < int_of_num (0 : Nat))) (2 : Nat)) (n2w (3 : Nat)) : word α))
                          (LENGTH (n2mw (Num (ABS i)) : List (word α)))) ∧
                      m a =
                        Word
                          (n2w
                            (make_header c
                              (w2n
                                (word_or (word_lsl (b2w (i < int_of_num (0 : Nat))) (2 : Nat)) (n2w (3 : Nat)) : word α))
                              (LENGTH (n2mw (Num (ABS i)) : List (word α))))) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,v1)::(Number i2,v2)::vars) ∧ good_dimindex (:α) ∧
  ¬small_int (dimindex (:α)) i1 ∧ ¬small_int (dimindex (:α)) i2 ⇒
  ∃w1 w2 a1 a2 x1 x2.
    v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧ m a1 = Word x1 ∧
    m a2 = Word x2 ∧ (x1 ≠ x2 ⇒ decode_length c x1 = decode_length c x2 ⇒ (16w && x1 = 0w ⇎ 16w && x2 = 0w)) -/
theorem memory_rel_bignum_cmp {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (v1 : word_loc α) (i2 : Int) (v2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, v1) :: (v.Number i2, v2) :: vars) ∧
        good_dimindex α ∧ ¬small_int (dimindex α) i1 ∧ ¬small_int (dimindex α) i2 →
      ∃ w1 w2 a1 a2 x1 x2,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            get_real_addr c st w1 = some a1 ∧
              get_real_addr c st w2 = some a2 ∧
                m a1 = Word x1 ∧
                  m a2 = Word x2 ∧
                    (¬x1 = x2 →
                      decode_length c x1 = decode_length c x2 →
                        ¬(word_and (n2w 16) x1 = n2w 0) = (word_and (n2w 16) x2 = n2w 0)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ∧ ¬small_int (dimindex (:α)) i ∧ good_dimindex (:α) ⇒
  ∃w x a y.
    v = Word w ∧ w && 1w ≠ 0w ∧ get_real_addr c st w = SOME a ∧ a ∈ dm ∧ m a = Word x ∧ x && 8w ≠ 0w ∧
    a + bytes_in_word ∈ dm ∧ m (a + bytes_in_word) = Word (n2w (Num (ABS i))) ∧ (x && 16w = 0w ⇔ 0 ≤ i) -/
theorem memory_rel_Number_bignum_IMP {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) ∧ ¬small_int (dimindex α) i ∧ good_dimindex α →
      ∃ (w : word α),
        ∃ (x : word α),
          ∃ (a : word α),
            ∃ (y : β),
              v = Word w ∧
                ¬word_and w (n2w (1 : Nat)) = n2w (0 : Nat) ∧
                  get_real_addr c st w = some a ∧
                    IN a dm ∧
                      m a = Word x ∧
                        ¬word_and x (n2w (8 : Nat)) = n2w (0 : Nat) ∧
                          IN (word_add a bytes_in_word) dm ∧
                            m (word_add a bytes_in_word) = Word (n2w (Num (ABS i))) ∧
                              (word_and x (n2w (16 : Nat)) = n2w (0 : Nat)) = (int_of_num (0 : Nat) ≤ i) := by
  hol4 ⟨⟩ (metis_tac [memory_rel_Number_bignum_IMP_ALT])

/- HOL4: memory_rel c be ts refs sp st m dm ((Word64 w64,v)::vars) ∧ good_dimindex (:α) ⇒
  ∃ptr x w.
    v = Word (get_addr c ptr (Word 0w)) ∧ get_real_addr c st (get_addr c ptr (Word 0w)) = SOME x ∧ x ∈ dm ∧
    m x = Word w ∧ word_bit 3 w ∧ ¬word_bit 4 w ∧ word_bit 2 w ∧ x + bytes_in_word ∈ dm ∧
    if dimindex (:α) < 64 then
      m (x + bytes_in_word) = Word ((63 >< 32) w64) ∧ x + bytes_in_word ≪ 1 ∈ dm ∧
      m (x + bytes_in_word ≪ 1) = Word ((31 >< 0) w64) ∧ decode_length c w = 2w ∧ w = n2w (make_header c word64_tag 2)
    else m (x + bytes_in_word) = Word ((63 >< 0) w64) ∧ decode_length c w = 1w ∧ w = n2w (make_header c word64_tag 1) -/
theorem memory_rel_Word64_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (w64 : word (Fin 64)) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Word64 w64, v) :: vars) ∧ good_dimindex α →
      ∃ ptr x w,
        v = Word (get_addr c ptr (Word (n2w 0))) ∧
          get_real_addr c st (get_addr c ptr (Word (n2w 0))) = some x ∧
            IN x dm ∧
              m x = Word w ∧
                word_bit 3 w ∧
                  ¬word_bit 4 w ∧
                    word_bit 2 w ∧
                      IN (word_add x bytes_in_word) dm ∧
                        if dimindex α < 64 then
                          m (word_add x bytes_in_word) = Word (word_extract 63 32 w64) ∧
                            IN (word_add x (word_lsl bytes_in_word 1)) dm ∧
                              m (word_add x (word_lsl bytes_in_word 1)) = Word (word_extract 31 0 w64) ∧
                                decode_length c w = n2w 2 ∧ w = n2w (make_header c word64_tag 2)
                        else
                          m (word_add x bytes_in_word) = Word (word_extract 63 0 w64) ∧
                            decode_length c w = n2w 1 ∧ w = n2w (make_header c word64_tag 1) := by replayed

/- HOL4: good_dimindex (:α) ∧ n < 2 ** (dimindex (:α) − 2) ∧ memory_rel c be ts refs sp st m dm vars ⇒
  memory_rel c be ts refs sp st m dm ((Number (&n),Word (n2w n ≪ 1))::vars) -/
theorem IMP_memory_rel_Number_num3 {α : Type} [Nonempty α] (n : Nat) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    good_dimindex α ∧ n < 2 ^ (dimindex α - 2) ∧ memory_rel c be ts refs sp st m dm vars →
      memory_rel c be ts refs sp st m dm ((v.Number (int_of_num n), Word (word_lsl (n2w n) 1)) :: vars) := by replayed

/- HOL4: good_dimindex (:α) ∧ n < 2 ** (dimindex (:α) − 4) ∧ memory_rel c be ts refs sp st m dm vars ⇒
  memory_rel c be ts refs sp st m dm ((Number (&n),Word (n2w n ≪ 1))::vars) -/
theorem IMP_memory_rel_Number_num {α : Type} [Nonempty α] (n : Nat) (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    good_dimindex α ∧ n < 2 ^ (dimindex α - 4) ∧ memory_rel c be ts refs sp st m dm vars →
      memory_rel c be ts refs sp st m dm ((v.Number (int_of_num n), Word (word_lsl (n2w n) 1)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,w1)::(Number i2,w2)::vars) ∧
  (small_int (dimindex (:α)) i1 ∨ small_int (dimindex (:α)) i2) ∧ good_dimindex (:α) ⇒
  ∃v1 v2. w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 = v2 ⇔ i1 = i2) -/
theorem memory_rel_Number_EQ {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word_loc α) (i2 : Int) (w2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, w1) :: (v.Number i2, w2) :: vars) ∧
        (small_int (dimindex α) i1 ∨ small_int (dimindex α) i2) ∧ good_dimindex α →
      ∃ v1 v2, w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 = v2) = (i1 = i2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,w1)::(Number i2,w2)::vars) ∧ small_int (dimindex (:α)) i1 ∧
  small_int (dimindex (:α)) i2 ∧ good_dimindex (:α) ⇒
  ∃v1 v2. w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 < v2 ⇔ i1 < i2) -/
theorem memory_rel_Number_LESS {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word_loc α) (i2 : Int) (w2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, w1) :: (v.Number i2, w2) :: vars) ∧
        small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 ∧ good_dimindex α →
      ∃ v1 v2, w1 = Word v1 ∧ w2 = Word v2 ∧ word_lt v1 v2 = (i1 < i2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,w1)::(Number i2,w2)::vars) ∧ small_int (dimindex (:α)) i1 ∧
  small_int (dimindex (:α)) i2 ∧ good_dimindex (:α) ⇒
  ∃v1 v2. w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 ≤ v2 ⇔ i1 ≤ i2) -/
theorem memory_rel_Number_LESS_EQ {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word_loc α) (i2 : Int) (w2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, w1) :: (v.Number i2, w2) :: vars) ∧
        small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 ∧ good_dimindex α →
      ∃ v1 v2, w1 = Word v1 ∧ w2 = Word v2 ∧ word_le v1 v2 = (i1 ≤ i2) := by
  hol4 ⟨⟩ (rw_ []
  \\ drule memory_rel_Number_LESS
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ drule memory_rel_Number_EQ
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ fs [WORD_LESS_OR_EQ, integer.INT_LE_LT])

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word w)::vars) ∧ good_dimindex (:α) ∧ small_int (dimindex (:α)) i1 ⇒
  (word_msb w ⇔ i1 < 0) -/
theorem memory_rel_Number_word_msb {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word w) :: vars) ∧ good_dimindex α ∧ small_int (dimindex α) i1 →
      word_msb w = (i1 < int_of_num 0) := by replayed

/- HOL4: n * 2 ** k < dimword (:α) ∧ m * 2 ** k < dimword (:α) ∧ 0 < k ∧ n2w n ≪ k ‖ 1w = n2w m ≪ k ‖ 1w ⇒ n = m -/
theorem memory_rel_RefPtr_EQ_lemma {α : Type} [Nonempty α] (n : Nat) (k : Nat) (m : Nat) :
    n * (2 : Nat) ^ k < dimword α ∧
        m * (2 : Nat) ^ k < dimword α ∧
          0 < k ∧ (word_or (word_lsl (n2w n) k) (n2w 1) : word α) = word_or (word_lsl (n2w m) k) (n2w 1) →
      n = m := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr T i1,w1)::(RefPtr T i2,w2)::vars) ∧ good_dimindex (:α) ⇒
  ∃v1 v2. w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 = v2 ⇔ i1 = i2) -/
theorem memory_rel_RefPtr_EQ {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Nat) (w1 : word_loc α) (i2 : Nat) (w2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr True i1, w1) :: (v.RefPtr True i2, w2) :: vars) ∧ good_dimindex α →
      ∃ v1 v2, w1 = Word v1 ∧ w2 = Word v2 ∧ (v1 = v2) = (i1 = i2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr b1 i1,Word w1)::(RefPtr b2 i1,Word w2)::vars) ∧ good_dimindex (:α) ∧
  lookup i1 refs = SOME (ByteArray ys_fl ys) ⇒
  w1 = w2 -/
theorem memory_rel_RefPtr_EQ_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (b1 : Prop) (i1 : Nat) (w1 : word α) (b2 : Prop) (w2 : word α) (vars : List (v × word_loc α)) (ys_fl : Prop) (ys : List (word (Fin 8))) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr b1 i1, Word w1) :: (v.RefPtr b2 i1, Word w2) :: vars) ∧
        good_dimindex α ∧ lookup i1 refs = some (bvlSem.ByteArray ys_fl ys) →
      w1 = w2 := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Boolv T,Word 2w)::vars) -/
theorem memory_rel_Boolv_T {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm ((Boolv True, Word (n2w 2)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Boolv F,Word 0w)::vars) -/
theorem memory_rel_Boolv_F {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm ((Boolv False, Word (n2w 0)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ good_dimindex (:α) ∧ (b ⇒ v = Word 2w) ∧ (¬b ⇒ v = Word 0w) ⇒
  memory_rel c be ts refs sp st m dm ((Boolv b,v)::vars) -/
theorem memory_rel_Boolv {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (b : Prop) (v : word_loc α) :
    memory_rel c be ts refs sp st m dm vars ∧ good_dimindex α ∧ (b → v = Word (n2w 2)) ∧ (¬b → v = Word (n2w 0)) →
      memory_rel c be ts refs sp st m dm ((Boolv b, v) :: vars) := by
  hol4 ⟨⟩ (rw_ []
  \\ Cases_on b
  \\ gvs []
  >- (irule memory_rel_Boolv_T
   \\ gvs [])
  >- (irule memory_rel_Boolv_F
   \\ gvs []))

/- HOL4: word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs stack ⇒ sp ≤ limit -/
theorem word_ml_inv_SP_LIMIT {α : Type} [Nonempty α] (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) (c : config) (refs : spt (ref v)) (stack : List (v × word_loc α)) :
    word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs stack → sp ≤ limit := by
  hol4 ⟨⟩ (rw_ []
  \\ Cases_on (sp = 0)
  \\ fs [word_ml_inv_def, abs_ml_inv_def, heap_ok_def, unused_space_inv_def]
  \\ imp_res_tac heap_lookup_SPLIT
  \\ rw_ []
  \\ fs [heap_length_APPEND, heap_length_def, el_length_def]
  \\ decide_tac)

/- HOL4: small_int (dimindex (:α)) i ∧ good_dimindex (:α) ⇒ w2i (i2w (2 * i)) = 2 * i -/
theorem small_int_w2i_i2w {α : Type} [Nonempty α] (i : Int) :
    small_int (dimindex α) i ∧ good_dimindex α → w2i (i2w (int_of_num 2 * i) : word α) = int_of_num 2 * i := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,Word wi)::(Number j,Word wj)::vars) ∧ ¬word_bit 0 wi ∧ ¬word_bit 0 wj ∧
  good_dimindex (:α) ∧ w2i (wi + wj) = w2i wi + w2i wj ⇒
  memory_rel c be ts refs sp st m dm ((Number (i + j),Word (wi + wj))::vars) -/
theorem memory_rel_Add {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (wi : word α) (j : Int) (wj : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i, Word wi) :: (v.Number j, Word wj) :: vars) ∧
        ¬word_bit 0 wi ∧ ¬word_bit 0 wj ∧ good_dimindex α ∧ w2i (word_add wi wj) = w2i wi + w2i wj →
      memory_rel c be ts refs sp st m dm ((v.Number (i + j), Word (word_add wi wj)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,Word wi)::(Number j,Word wj)::vars) ∧ ¬word_bit 0 wi ∧ ¬word_bit 0 wj ∧
  good_dimindex (:α) ∧ w2i (wi − wj) = w2i wi − w2i wj ⇒
  memory_rel c be ts refs sp st m dm ((Number (i − j),Word (wi − wj))::vars) -/
theorem memory_rel_Sub {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (wi : word α) (j : Int) (wj : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i, Word wi) :: (v.Number j, Word wj) :: vars) ∧
        ¬word_bit 0 wi ∧ ¬word_bit 0 wj ∧ good_dimindex α ∧ w2i (word_sub wi wj) = w2i wi - w2i wj →
      memory_rel c be ts refs sp st m dm ((v.Number (i - j), Word (word_sub wi wj)) :: vars) := by replayed

/- HOL4: ¬(i < 0) ⇔ ∃n. i = &n -/
theorem exists_num (i : Int) : (¬i < int_of_num 0) = ∃ n, i = int_of_num n := by
  unfold int_of_num
  apply propext
  constructor
  · intro h
    exact ⟨i.toNat, by omega⟩
  · rintro ⟨n, rfl⟩
    omega

/- HOL4: good_dimindex (:α) ⇒ small_int (dimindex (:α)) (&w2n w) -/
theorem small_int_w2n {α : Type} [Nonempty α] (w : word (Fin 8)) :
    good_dimindex α → small_int (dimindex α) (int_of_num (w2n w)) := by replayed
attribute [hol_ss] small_int_w2n

/- HOL4: memory_rel c be ts refs sp st m dm ((Number (&w2n i),Word wi)::(Number (&w2n j),Word wj)::vars) ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Number (&w2n (i && j)),Word (wi && wj))::vars) -/
theorem memory_rel_And {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : word (Fin 8)) (wi : word α) (j : word (Fin 8)) (wj : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm
          ((v.Number (int_of_num (w2n i)), Word wi) :: (v.Number (int_of_num (w2n j)), Word wj) :: vars) ∧
        good_dimindex α →
      memory_rel c be ts refs sp st m dm ((v.Number (int_of_num (w2n (word_and i j))), Word (word_and wi wj)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number (&w2n i),Word wi)::(Number (&w2n j),Word wj)::vars) ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Number (&w2n (i ‖ j)),Word (wi ‖ wj))::vars) -/
theorem memory_rel_Or {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : word (Fin 8)) (wi : word α) (j : word (Fin 8)) (wj : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm
          ((v.Number (int_of_num (w2n i)), Word wi) :: (v.Number (int_of_num (w2n j)), Word wj) :: vars) ∧
        good_dimindex α →
      memory_rel c be ts refs sp st m dm ((v.Number (int_of_num (w2n (word_or i j))), Word (word_or wi wj)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number (&w2n i),Word wi)::(Number (&w2n j),Word wj)::vars) ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm ((Number (&w2n (i ⊕ j)),Word (wi ⊕ wj))::vars) -/
theorem memory_rel_Xor {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : word (Fin 8)) (wi : word α) (j : word (Fin 8)) (wj : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm
          ((v.Number (int_of_num (w2n i)), Word wi) :: (v.Number (int_of_num (w2n j)), Word wj) :: vars) ∧
        good_dimindex α →
      memory_rel c be ts refs sp st m dm ((v.Number (int_of_num (w2n (word_xor i j))), Word (word_xor wi wj)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,v)::vars) ⇒ ∃w. v = Word w -/
theorem memory_rel_Number_IMP_Word {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: vars) → ∃ w, v = Word w := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,v)::(Number j,w)::vars) ⇒ ∃w1 w2. v = Word w1 ∧ w = Word w2 -/
theorem memory_rel_Number_IMP_Word_2 {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (v : word_loc α) (j : Int) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Number i, v) :: (dataSem.v.Number j, w) :: vars) →
      ∃ w1 w2, v = Word w1 ∧ w = Word w2 := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ⇒ memory_rel c be ts refs 0 st m dm vars -/
theorem memory_rel_zero_space {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars → memory_rel c be ts refs 0 st m dm vars := by
  hol4 ⟨⟩ (fs [memory_rel_def, heap_in_memory_store_def]
  \\ rw_ []
  \\ fs []
  \\ rpt (asm_exists_tac
   \\ fs [])
  \\ metis_tac [])

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ sp' ≤ sp ⇒ memory_rel c be ts refs sp' st m dm vars -/
theorem memory_rel_less_space {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (sp' : Nat) :
    memory_rel c be ts refs sp st m dm vars ∧ sp' ≤ sp → memory_rel c be ts refs sp' st m dm vars := by
  hol4 ⟨⟩ (rw_ [memory_rel_def]
  \\ asm_exists_tac
  \\ simp_ [])

/- HOL4: i < dimindex (:α) ⇒ (all_ones e b ' i ⇔ b ≤ i ∧ i < e) -/
theorem all_ones_bit {α : Type} [Nonempty α] (i : Nat) (e : Nat) (b : Nat) :
    i < dimindex α → fcp_index (all_ones e b : word α) i = (b ≤ i ∧ i < e) := by replayed

/- HOL4: maxout_bits n l b ' i ∧ i < dimindex (:α) ⇒ b ≤ i ∧ i < b + l -/
theorem maxout_bits_bit {α : Type} [Nonempty α] (n : Nat) (l : Nat) (b : Nat) (i : Nat) :
    fcp_index (maxout_bits n l b : word α) i ∧ i < dimindex α → b ≤ i ∧ i < b + l := by replayed

/- HOL4: i < dimindex (:α) ∧ maxout_bits tag k n ' i ⇒ i < n + k -/
theorem maxout_bits_IMP {α : Type} [Nonempty α] (i : Nat) (tag : Nat) (k : Nat) (n : Nat) :
    i < dimindex α ∧ fcp_index (maxout_bits tag k n : word α) i → i < n + k := by
  hol4 ⟨⟩ (rw_ []
  \\ imp_res_tac maxout_bits_bit
  \\ fs [])

/- HOL4: make_cons_ptr conf f tag len = Word (f ≪ (shift_length conf − shift (dimindex (:α))) ‖ 1w ‖ ptr_bits conf tag len) -/
theorem make_cons_ptr_thm {α : Type} [Nonempty α] (conf : config) (f : word α) (tag : Nat) (len : Nat) :
    make_cons_ptr conf f tag len =
      Word (word_or (word_lsl f (shift_length conf - word_shift (dimindex α))) (word_or (n2w 1) (ptr_bits conf tag len))) := by replayed

/- HOL4: Num (ABS (&n)) = n ∧ Num (ABS (-&n)) = n -/
theorem Num_ABS_lemmas (n : Nat) : Num (ABS (int_of_num n)) = n ∧ Num (ABS (-int_of_num n)) = n := by replayed

/- HOL4: ∀xs1 xs2 f1 f2 a1 a2.
    LENGTH xs1 = LENGTH xs2 ∧ LENGTH xs1 < dimword (:α) ∧ (word_list (a1 + bytes_in_word) (MAP Word xs1) * f1) (fun2set (m,dm)) ∧
    (word_list (a2 + bytes_in_word) (MAP Word xs2) * f2) (fun2set (m,dm)) ⇒
    word_cmp_loop (n2w (LENGTH xs1)) (a1 + bytes_in_word * n2w (LENGTH xs1)) (a2 + bytes_in_word * n2w (LENGTH xs1)) dm m =
    SOME (case mw_cmp xs1 xs2 of NONE => 1w | SOME T => 0w | SOME F => 2w) -/
theorem word_cmp_loop_thm {α : Type} [Nonempty α] (m : word α → word_loc α) (dm : word α → Prop) (xs1 : List (word α)) (xs2 : List (word α)) (f1 : (word α × word_loc α → Prop) → Prop) (f2 : (word α × word_loc α → Prop) → Prop) (a1 : word α) (a2 : word α) :
    LENGTH xs1 = LENGTH xs2 ∧
        LENGTH xs1 < dimword α ∧
          STAR (word_list (word_add a1 bytes_in_word) (MAP Word xs1)) f1 (fun2set (m, dm)) ∧
            STAR (word_list (word_add a2 bytes_in_word) (MAP Word xs2)) f2 (fun2set (m, dm)) →
      word_cmp_loop (n2w (LENGTH xs1)) (word_add a1 (word_mul bytes_in_word (n2w (LENGTH xs1))))
          (word_add a2 (word_mul bytes_in_word (n2w (LENGTH xs1)))) dm m =
        some
          (match mw_cmp xs1 xs2 with
          | none => n2w 1
          | some v => if v then n2w 0 else n2w 2) := by replayed_by_kernel

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,v1)::(Number i2,v2)::vars) ∧ good_dimindex (:α) ⇒
  ∃w1 w2.
    v1 = Word w1 ∧ v2 = Word w2 ∧
    if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then (i1 < i2 ⇔ w1 < w2) ∧ (i1 = i2 ⇔ w1 = w2)
    else if ¬word_bit 0 w1 ∧ word_bit 0 w2 then
      i1 ≠ i2 ∧
      ∃a x2.
        get_real_addr c st w2 = SOME a ∧ m a = Word x2 ∧ a ∈ dm ∧ word_cmp_res i1 i2 = if x2 && 16w = 0w then 0w else 2w
    else if word_bit 0 w1 ∧ word_bit 0 w2 then
      ∃a1 x1 a2 x2.
        get_real_addr c st w1 = SOME a1 ∧ m a1 = Word x1 ∧ a1 ∈ dm ∧ get_real_addr c st w2 = SOME a2 ∧ m a2 = Word x2 ∧
        a2 ∈ dm ∧
        if x1 = x2 then
          (let
             (a1,a2) = if x1 && 16w = 0w then (a1,a2) else (a2,a1)
           in
             word_cmp_loop (decode_length c x1) (a1 + bytes_in_word * decode_length c x1)
               (a2 + bytes_in_word * decode_length c x2) dm m = SOME (word_cmp_res i1 i2))
        else
          word_cmp_res i1 i2 =
          if x1 && 16w = 0w then
            if x2 && 16w = 0w then if decode_length c x1 <₊ decode_length c x2 then 0w else 2w else 2w
          else if x2 && 16w = 0w then 0w
          else if decode_length c x1 <₊ decode_length c x2 then 2w
          else 0w
    else T -/
theorem memory_rel_Number_cmp {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (v1 : word_loc α) (i2 : Int) (v2 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, v1) :: (v.Number i2, v2) :: vars) ∧ good_dimindex α →
      ∃ w1 w2,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then (i1 < i2) = word_lt w1 w2 ∧ (i1 = i2) = (w1 = w2)
            else
              if ¬word_bit 0 w1 ∧ word_bit 0 w2 then
                ¬i1 = i2 ∧
                  ∃ a x2,
                    get_real_addr c st w2 = some a ∧
                      m a = Word x2 ∧
                        IN a dm ∧ (word_cmp_res i1 i2 : word α) = if word_and x2 (n2w 16) = n2w 0 then n2w 0 else n2w 2
              else
                if word_bit 0 w1 ∧ word_bit 0 w2 then
                  ∃ a1 x1 a2 x2,
                    get_real_addr c st w1 = some a1 ∧
                      m a1 = Word x1 ∧
                        IN a1 dm ∧
                          get_real_addr c st w2 = some a2 ∧
                            m a2 = Word x2 ∧
                              IN a2 dm ∧
                                if x1 = x2 then
                                  let (a1, a2) := if word_and x1 (n2w 16) = n2w 0 then (a1, a2) else (a2, a1);
                                  word_cmp_loop (decode_length c x1)
                                      (word_add a1 (word_mul bytes_in_word (decode_length c x1)))
                                      (word_add a2 (word_mul bytes_in_word (decode_length c x2))) dm m =
                                    some (word_cmp_res i1 i2)
                                else
                                  (word_cmp_res i1 i2 : word α) =
                                    if word_and x1 (n2w 16) = n2w 0 then
                                      if word_and x2 (n2w 16) = n2w 0 then
                                        if word_lo (decode_length c x1) (decode_length c x2) then n2w 0 else n2w 2
                                      else n2w 2
                                    else
                                      if word_and x2 (n2w 16) = n2w 0 then n2w 0
                                      else if word_lo (decode_length c x1) (decode_length c x2) then n2w 2 else n2w 0
                else True := by replayed

/- HOL4: ∀l b dm m x. word_cmp_loop l b b dm m = SOME x ⇒ x = 1w -/
theorem word_cmp_loop_refl {α : Type} [Nonempty α] (l : word α) (b : word α) (dm : word α → Prop) (m : word α → word_loc α) (x : word α) :
    word_cmp_loop l b b dm m = some x → x = n2w 1 := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts' n ls,v)::vars) ∧ i < LENGTH ls ∧ good_dimindex (:α) ⇒
  ∃w a y.
    get_real_offset (Smallnum (&i)) = SOME y ∧ v = Word w ∧ get_real_addr c st w = SOME a ∧ a + y ∈ dm ∧
    memory_rel c be ts refs sp st m dm ((ls❲i❳,m (a + y))::(Block ts' n ls,v)::vars) -/
theorem memory_rel_Block_MEM {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts' : Nat) (n : Nat) (ls : List v) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (i : Nat) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Block ts' n ls, v) :: vars) ∧ i < LENGTH ls ∧ good_dimindex α →
      ∃ w a y,
        get_real_offset (Smallnum (int_of_num i)) = some y ∧
          v = Word w ∧
            get_real_addr c st w = some a ∧
              IN (word_add a y) dm ∧
                memory_rel c be ts refs sp st m dm ((EL i ls, m (word_add a y)) :: (dataSem.v.Block ts' n ls, v) :: vars) := by replayed

/- HOL4: ¬Smallnum i ' 0 -/
theorem Smallnum_0 {α : Type} [Nonempty α] (i : Int) : ¬fcp_index (Smallnum i : word α) 0 := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm (x1::x2::x3::vars) ⇒ memory_rel c be ts refs sp st m dm (x3::x1::x2::vars) -/
theorem memory_rel_rotate3 {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (x1 : v × word_loc α) (x2 : v × word_loc α) (x3 : v × word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm (x1 :: x2 :: x3 :: vars) →
      memory_rel c be ts refs sp st m dm (x3 :: x1 :: x2 :: vars) := by
  rintro ⟨heap, limit, a, free, sp1, gens, hstore, hinv, hlimit, hspace⟩
  refine ⟨heap, limit, a, free, sp1, gens, hstore, ?_, hlimit, hspace⟩
  simp only [word_ml_inv, abs_ml_inv, bc_stack_ref_inv, MAP, List.map_cons] at hinv ⊢
  obtain ⟨roots, ⟨hroots, hheap, hgc, hunused, f, tf, hf, hdom, htf, hts,
    hbound, hbe, hblocks, hvals, hrefs⟩, hwords⟩ := hinv
  rcases roots with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rs⟩⟩⟩ <;>
    simp only [LIST_REL] at hwords
  · exact False.elim hwords.2
  · exact False.elim hwords.2.2
  simp only [LIST_REL] at hvals
  have rotate (P Q R S : Prop) : (R ∨ P ∨ Q ∨ S) = (P ∨ Q ∨ R ∨ S) := by
    apply propext
    rw [@or_left_comm R P _, @or_left_comm R Q _]
  have mem_rotate {β : Type} (x y z t : β) (xs : List β) :
      MEM t (z :: x :: y :: xs) = MEM t (x :: y :: z :: xs) := by
    simp only [MEM, List.mem_cons]
    exact rotate _ _ _ _
  have mem_values (t x : v) (xs : List v) :
      MEM t (v_all_vs (x :: xs)) = (MEM t (v_all_vs [x]) ∨ MEM t (v_all_vs xs)) := by
    cases x <;> simp [MEM, v_all_vs, APPEND, or_assoc]
  have values_rotate (t : v) :
      MEM t (v_all_vs (x3.1 :: x1.1 :: x2.1 :: MAP Prod.fst vars)) =
      MEM t (v_all_vs (x1.1 :: x2.1 :: x3.1 :: MAP Prod.fst vars)) := by
    simp only [mem_values t x3.1 (x1.1 :: x2.1 :: _), mem_values t x1.1 (x2.1 :: _),
      mem_values t x2.1 (x3.1 :: _), mem_values t x2.1 (MAP Prod.fst vars),
      mem_values t x3.1 (MAP Prod.fst vars)]
    exact rotate _ _ _ _
  refine ⟨r3 :: r1 :: r2 :: rs, ⟨?_, hheap, hgc, hunused, f, tf, hf, hdom, htf,
    ?_, hbound, hbe, ?_, ?_, ?_⟩, ?_⟩
  · intro ptr u h
    apply hroots ptr u
    rwa [mem_rotate r1 r2 r3] at h
  · simpa only [all_ts, mem_rotate x1.1 x2.1 x3.1] using hts
  · simpa only [all_vs, values_rotate] using hblocks
  · exact ⟨hvals.2.2.1, hvals.1, hvals.2.1, hvals.2.2.2⟩
  · simpa only [reachable_refs, mem_rotate x1.1 x2.1 x3.1] using hrefs
  · exact ⟨hwords.2.2.1, hwords.1, hwords.2.1, hwords.2.2.2⟩

/- HOL4: v_inv c (Block ts n l) refs (v,f,tf,heap) ∧ heap_in_memory_store heap a sp sp1 gens c s m dm limit ⇒
  n < dimword (:α) DIV 4 -/
theorem v_inv_Block_tag_limit {α : Type} [Nonempty α] (c : config) (ts : Nat) (n : Nat) (l : List v) (refs : spt (ref v)) (v : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (s : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (limit : Nat) :
    v_inv c (dataSem.v.Block ts n l) refs (v, f, tf, heap) ∧ heap_in_memory_store heap a sp sp1 gens c s m dm limit →
      n < dimword α / 4 := by replayed

/- HOL4: ∀v w vars.
    memory_rel c b ts refs sp st m dm ((v,w)::vars) ∧ elements_list (v::MAP FST vars) ∧ good_dimindex (:α) ⇒
    ∃ls.
      memory_rel c b ts refs sp st m dm (ls ++ (v,w)::vars) ∧ v_depth v = LENGTH ls ∧
      elements_list (MAP FST ls ++ v::MAP FST vars) -/
theorem memory_rel_depth_limit {α : Type} [Nonempty α] (c : config) (b : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c b ts refs sp st m dm ((v, w) :: vars) ∧ elements_list (v :: MAP Prod.fst vars) ∧ good_dimindex α →
      ∃ ls,
        memory_rel c b ts refs sp st m dm (APPEND ls ((v, w) :: vars)) ∧
          v_depth v = LENGTH ls ∧ elements_list (APPEND (MAP Prod.fst ls) (v :: MAP Prod.fst vars)) := by replayed

/- HOL4: ¬ALL_DISTINCT (MAP SND xs) ⇒ ∃xs1 xs2 xs3 x y1 y2. xs = xs1 ++ [(y1,x)] ++ xs2 ++ [(y2,x)] ++ xs3 -/
theorem not_all_distinct_map_snd {β α : Type} [Nonempty β] [Nonempty α] (xs : List (β × α)) :
    ¬ALL_DISTINCT (MAP Prod.snd xs) →
      ∃ xs1 xs2 xs3 x y1 y2, xs = APPEND (APPEND (APPEND (APPEND xs1 [(y1, x)]) xs2) [(y2, x)]) xs3 := by replayed

/- HOL4: x ∈ all_vs refs (x::xs) -/
theorem IN_all_vs_HD (x : v) (refs : spt (ref v)) (xs : List v) : IN x (all_vs refs (x :: xs)) := by
  hol4 ⟨⟩ (Cases_on x
  \\ gvs [all_vs_def, v_all_vs_def])

/- HOL4: x ∈ all_vs refs xs ⇒ x ∈ all_vs refs (y::xs) -/
theorem IN_all_vs_TL (x : v) (refs : spt (ref v)) (xs : List v) (y : v) :
    IN x (all_vs refs xs) → IN x (all_vs refs (y :: xs)) := by
  hol4 ⟨⟩ (gvs [all_vs_def, v_all_vs_def]
  \\ rw_ []
  \\ gvs []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  \\ rpt disj2_tac
  \\ Cases_on y
  \\ gvs [all_vs_def, v_all_vs_def])

/- HOL4: w2 ⋙ n = 0w ⇒ (w1 ‖ w2) ⋙ n = w1 ⋙ n -/
theorem get_lowerbits_shift_length {α : Type} [Nonempty α] (w2 : word α) (n : Nat) (w1 : word α) :
    word_lsr w2 n = n2w 0 → word_lsr (word_or w1 w2) n = word_lsr w1 n := by replayed

/- HOL4: n1 * 2 ** l < dimword (:α) ⇒ n2w n1 ≪ l ⋙ l = n2w n1 -/
theorem shift_shift {α : Type} [Nonempty α] (n1 : Nat) (l : Nat) :
    n1 * (2 : Nat) ^ l < dimword α → (word_lsr (word_lsl (n2w n1) l) l : word α) = n2w n1 := by replayed

/- HOL4: good_dimindex (:α) ⇒ word_addr c (Data a1) ≠ Word (get_addr c n a2) -/
theorem word_addr_Data_NE_get_addr {α : Type} [Nonempty α] (c : config) (a1 : word_loc α) (n : Nat) (a2 : word_loc α) :
    good_dimindex α → ¬word_addr c (heap_address.Data a1) = Word (get_addr c n a2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block t1 a1 b1,x)::(Block t2 a2 b2,x)::rest) ∧ good_dimindex (:α) ⇒
  Block t1 a1 b1 = Block t2 a2 b2 -/
theorem memory_rel_Block_ptr_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (t1 : Nat) (a1 : Nat) (b1 : List v) (x : word_loc α) (t2 : Nat) (a2 : Nat) (b2 : List v) (rest : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Block t1 a1 b1, x) :: (v.Block t2 a2 b2, x) :: rest) ∧ good_dimindex α →
      v.Block t1 a1 b1 = v.Block t2 a2 b2 := by replayed

/- HOL4: (∀refs left right result. left = right ∧ do_cmp refs left right = Cmp_val result ⇒ result = 0) ∧
  ∀refs left right result. left = right ∧ do_cmp_list refs left right = Cmp_val result ⇒ result = 0 -/
theorem do_cmp_refl {α : Type} [Nonempty α] :
    (∀ (refs : spt (ref α)) (left right : v) (result : Int),
        left = right ∧ do_cmp refs left right = Cmp_val result → result = int_of_num 0) ∧
      ∀ (refs : spt (ref α)) (left right : List v) (result : Int),
        left = right ∧ do_cmp_list refs left right = Cmp_val result → result = int_of_num 0 := by replayed

/- HOL4: ∀v1 v2 w result. good_dimindex (:α) ∧ do_cmp refs v1 v2 = Cmp_val result ∧ memory_rel c be ts refs sp st m dm ((v1,w)::(v2,w)::vars) ⇒ result = 0 -/
theorem memory_rel_pointer_eq_lemma {α : Type} [Nonempty α] (refs : spt (ref v)) (c : config) (be : Prop) (ts : Nat) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (v1 : v) (v2 : v) (w : word_loc α) (result : Int) :
    good_dimindex α ∧
        do_cmp refs v1 v2 = Cmp_val result ∧ memory_rel c be ts refs sp st m dm ((v1, w) :: (v2, w) :: vars) →
      result = int_of_num 0 := by replayed

/- HOL4: ∀v1 v2 w result.
    memory_rel c be ts refs sp st m dm ((v1,w)::(v2,w)::vars) ∧ good_dimindex (:α) ∧ do_cmp refs v1 v2 = Cmp_val result ⇒
    result = 0 -/
theorem memory_rel_pointer_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (v1 : v) (v2 : v) (w : word_loc α) (result : Int) :
    memory_rel c be ts refs sp st m dm ((v1, w) :: (v2, w) :: vars) ∧
        good_dimindex α ∧ do_cmp refs v1 v2 = Cmp_val result →
      result = int_of_num 0 := by replayed

/- HOL4: elements_list xs ∧ xs ≠ [] ∧ (∃t a b. HD xs = Block t a b) ⇒
  EVERY (λx. ∃t a b. x = Block t a b) xs ∧ SORTED (λx y. vb_size x < vb_size y) xs -/
theorem elements_list_all_blocks (xs : List v) :
    (elements_list xs ∧ ¬xs = [] ∧ ∃ t a b, HD xs = v.Block t a b) →
      EVERY (fun x => ∃ t a b, x = v.Block t a b) xs ∧ SORTED (fun x y => vb_size x < vb_size y) xs := by replayed

/- HOL4: ∀vs vars tag a b.
    memory_rel c be ts refs sp st m dm vars ∧ elements_list vs ∧ vs = MAP FST vars ∧ good_dimindex (:α) ∧ vs ≠ [] ∧ HD vs = Block tag a b ⇒
    ALL_DISTINCT (MAP SND vars) -/
theorem memory_rel_elements_list_distinct_lemma {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List v) (vars : List (v × word_loc α)) (tag : Nat) (a : Nat) (b : List v) :
    memory_rel c be ts refs sp st m dm vars ∧
        elements_list vs ∧ vs = MAP Prod.fst vars ∧ good_dimindex α ∧ ¬vs = [] ∧ HD vs = v.Block tag a b →
      ALL_DISTINCT (MAP Prod.snd vars) := by replayed

/- HOL4: ∀vs vars.
    memory_rel c be ts refs sp st m dm vars ∧ elements_list vs ∧ vs = MAP FST vars ∧ good_dimindex (:α) ⇒
    ALL_DISTINCT (MAP SND (TL vars)) -/
theorem memory_rel_elements_list_distinct {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List v) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars ∧ elements_list vs ∧ vs = MAP Prod.fst vars ∧ good_dimindex α →
      ALL_DISTINCT (MAP Prod.snd (TL vars)) := by replayed

/- HOL4: ∀vs vars.
    memory_rel c be ts refs sp st m dm vars ∧ elements_list vs ∧ vs = MAP FST vars ∧ good_dimindex (:α) ⇒
    vars ≠ [] ⇒
    EVERY isWord (TL (MAP SND vars)) -/
theorem memory_rel_elements_list_words {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vs : List v) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars ∧ elements_list vs ∧ vs = MAP Prod.fst vars ∧ good_dimindex α →
      ¬vars = [] → EVERY isWord (TL (MAP Prod.snd vars)) := by replayed

/- HOL4: ∀v w vars.
    memory_rel c be ts refs sp st m dm ((v,w)::vars) ∧ good_dimindex (:α) ⇒ vb_size v ≤ dimword (:α) ** (v_depth v + 1) -/
theorem memory_rel_depth_size_limit {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) ∧ good_dimindex α → vb_size v ≤ dimword α ^ (v_depth v + 1) := by replayed

/- HOL4: (∀refs v1 v2 n b. vb_cmp_size refs v1 v2 = SOME (n,b) ⇒ n ≤ vb_size v1) ∧
  ∀refs v1 v2 n b. vb_cmp_size_list refs v1 v2 = SOME (n,b) ⇒ n ≤ SUM (MAP vb_size v1) + LENGTH v1 -/
theorem vb_cmp_size_IMP_vb_size {α : Type} [Nonempty α] :
    (∀ (refs : spt (ref α)) (v1 v2 : v) (n : Nat) (b : Int), vb_cmp_size refs v1 v2 = some (n, b) → n ≤ vb_size v1) ∧
      ∀ (refs : spt (ref α)) (v1 v2 : List v) (n : Nat) (b : Int),
        vb_cmp_size_list refs v1 v2 = some (n, b) → n ≤ SUM (MAP vb_size v1) + LENGTH v1 := by replayed

/- HOL4: ∀v w.
    memory_rel c be ts refs sp st m dm ((v1,w1)::(v2,w2)::vars) ∧ vb_cmp_size refs v1 v2 = SOME (n,b) ∧
    good_dimindex (:α) ⇒
    n * dimword (:α) < MustTerminate_limit (:α) − dimword (:α) -/
theorem memory_rel_limit {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (w1 : word_loc α) (v2 : v) (w2 : word_loc α) (vars : List (v × word_loc α)) (n : Nat) (b : Int) (v : β) (w : γ) :
    memory_rel c be ts refs sp st m dm ((v1, w1) :: (v2, w2) :: vars) ∧
        vb_cmp_size refs v1 v2 = some (n, b) ∧ good_dimindex α →
      n * dimword α < MustTerminate_limit α - dimword α := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,x1)::(v2,x1)::vars) ∧ do_cmp refs v1 v2 = Cmp_val result ∧ good_dimindex (:α) ⇒
  result = 0 -/
theorem memory_rel_ptr_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (x1 : word_loc α) (v2 : v) (vars : List (v × word_loc α)) (result : Int) :
    memory_rel c be ts refs sp st m dm ((v1, x1) :: (v2, x1) :: vars) ∧
        do_cmp refs v1 v2 = Cmp_val result ∧ good_dimindex α →
      result = int_of_num 0 := by
  hol4 ⟨⟩ (metis_tac [memory_rel_pointer_eq])

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts1 t1 v1,Word w1)::(Block ts2 t2 v2,Word w2)::vars) ∧ good_dimindex (:α) ∧ w1 ≠ w2 ∧ ¬word_bit 0 w1 ⇒
  LENGTH v1 ≠ LENGTH v2 ∨ t1 ≠ t2 -/
theorem memory_rel_Block_Block_small_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts1 : Nat) (t1 : Nat) (v1 : List v) (w1 : word α) (ts2 : Nat) (t2 : Nat) (v2 : List v) (w2 : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Block ts1 t1 v1, Word w1) :: (v.Block ts2 t2 v2, Word w2) :: vars) ∧
        good_dimindex α ∧ ¬w1 = w2 ∧ ¬word_bit 0 w1 →
      ¬LENGTH v1 = LENGTH v2 ∨ ¬t1 = t2 := by
  rintro ⟨hm, hd, hne, hbit⟩
  by_cases hl : LENGTH v1 = LENGTH v2
  case neg => exact Or.inl hl
  right
  rintro rfl
  apply hne
  obtain ⟨heap, limit, a, sp', sp1, gens, _, hinv, _⟩ := hm
  rw [word_ml_inv] at hinv
  obtain ⟨roots, habs, hwords⟩ := hinv
  rw [abs_ml_inv] at habs
  have hstack := habs.2.2.2.2
  rw [bc_stack_ref_inv] at hstack
  obtain ⟨f, tf, _, _, _, _, _, _, _, hvals, _⟩ := hstack
  cases roots with
  | nil => contradiction
  | cons x roots =>
    cases roots with
    | nil => exact False.elim hwords.2
    | cons y roots =>
      simp only [MAP, List.map_cons, LIST_REL] at hwords hvals
      have hpos : 0 < dimindex α := by unfold good_dimindex at hd; omega
      have h1 := Aux.M18PartG.block_form hpos hvals.1 hwords.1
      have h2 := Aux.M18PartG.block_form hpos hvals.2.1 hwords.2.1
      split at h1
      · next he =>
          have hv2 : v2 = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH, he.1] using hl.symm)
          rw [if_pos ⟨hv2, he.2⟩] at h2
          exact h1.trans h2.symm
      · exact False.elim (hbit h1)

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,x1)::(v2,x2)::vars) ∧ do_cmp refs v1 v2 = Cmp_val result ∧ good_dimindex (:α) ⇒
  ∃w1 w2. x1 = Word w1 ∧ x2 = Word w2 ∧ (¬word_bit 0 w1 ∨ ¬word_bit 0 w2 ⇒ (w1 = w2 ⇔ result = 0)) -/
theorem memory_rel_simple_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (x1 : word_loc α) (v2 : v) (x2 : word_loc α) (vars : List (v × word_loc α)) (result : Int) :
    memory_rel c be ts refs sp st m dm ((v1, x1) :: (v2, x2) :: vars) ∧
        do_cmp refs v1 v2 = Cmp_val result ∧ good_dimindex α →
      ∃ w1 w2, x1 = Word w1 ∧ x2 = Word w2 ∧ (¬word_bit 0 w1 ∨ ¬word_bit 0 w2 → (w1 = w2) = (result = int_of_num 0)) := by replayed

/- HOL4: ∀ck l x. fix_clock ck l x = SOME (w,l1,ck1) ⇒ ck1 ≤ ck ∧ l1 ≤ l -/
theorem fix_clock_IMP {α : Type} [Nonempty α] (w : α) (l1 : Nat) (ck1 : Nat) (ck : Nat) (l : Nat) (x : Option (α × Nat × Nat)) :
    fix_clock ck l x = some (w, l1, ck1) → ck1 ≤ ck ∧ l1 ≤ l := by
  hol4 ⟨ck l x⟩ (recInduct fix_clock_ind
  \\ fs [fix_clock_def]
  \\ rw_ [])

/- HOL4: ∀k a1 a2 r1 r2 dm m be d vals1 vals2.
    (∀i. i < LENGTH vals1 ⇒ mem_load_byte_aux m dm be (a1 + n2w i) = SOME vals1❲i❳) ∧
    (∀i. i < LENGTH vals2 ⇒ mem_load_byte_aux m dm be (a2 + n2w i) = SOME vals2❲i❳) ∧ k ≤ LENGTH vals1 ∧
    k ≤ LENGTH vals2 ∧ k < d ∧ d ≤ dimword (:α) ⇒
    word_str_cmp_loop a1 a2 r1 r2 (n2w k + bytes_in_word) dm m be d =
    SOME (find_diff (TAKE k vals1) (TAKE k vals2) r1 r2) -/
theorem word_str_loop_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (a1 : word α) (a2 : word α) (r1 : word β) (r2 : word γ) (dm : word α → Prop) (m : word α → word_loc α) (be : Prop) (d : Nat) (vals1 : List (word (Fin 8))) (vals2 : List (word (Fin 8))) :
    (∀ (i : Nat), i < LENGTH vals1 → mem_load_byte_aux m dm be (word_add a1 (n2w i)) = some (EL i vals1)) ∧
        (∀ (i : Nat), i < LENGTH vals2 → mem_load_byte_aux m dm be (word_add a2 (n2w i)) = some (EL i vals2)) ∧
          k ≤ LENGTH vals1 ∧ k ≤ LENGTH vals2 ∧ k < d ∧ d ≤ dimword α →
      word_str_cmp_loop a1 a2 r1 r2 (word_add (n2w k) bytes_in_word) dm m be d =
        some (find_diff (TAKE k vals1) (TAKE k vals2) r1 r2) := by replayed

/- HOL4: ∀zs z xs ys r.
    STRLEN xs ≤ STRLEN ys ⇒
    compare_aux (implode (STRING z (STRCAT zs xs))) (implode (STRING z (STRCAT zs ys))) r (STRLEN zs + 1) (STRLEN xs) =
    compare_aux (implode (STRCAT zs xs)) (implode (STRCAT zs ys)) r (STRLEN zs) (STRLEN xs) -/
theorem compoare_aux_append_xs (zs : List char) (z : char) (xs : List char) (ys : List char) (r : ordering) :
    LENGTH xs ≤ LENGTH ys →
      compare_aux (implode (z :: APPEND zs xs)) (implode (z :: APPEND zs ys)) r (LENGTH zs + 1) (LENGTH xs) =
        compare_aux (implode (APPEND zs xs)) (implode (APPEND zs ys)) r (LENGTH zs) (LENGTH xs) := by replayed

/- HOL4: ∀zs z xs ys r.
    STRLEN ys ≤ STRLEN xs ⇒
    compare_aux (implode (STRING z (STRCAT zs xs))) (implode (STRING z (STRCAT zs ys))) r (STRLEN zs + 1) (STRLEN ys) =
    compare_aux (implode (STRCAT zs xs)) (implode (STRCAT zs ys)) r (STRLEN zs) (STRLEN ys) -/
theorem compoare_aux_append_ys (zs : List char) (z : char) (xs : List char) (ys : List char) (r : ordering) :
    LENGTH ys ≤ LENGTH xs →
      compare_aux (implode (z :: APPEND zs xs)) (implode (z :: APPEND zs ys)) r (LENGTH zs + 1) (LENGTH ys) =
        compare_aux (implode (APPEND zs xs)) (implode (APPEND zs ys)) r (LENGTH zs) (LENGTH ys) := by replayed

/- HOL4: compare (implode (STRING x xs)) (implode (STRING x ys)) = compare (implode xs) (implode ys) -/
theorem compare_same (x : char) (xs : List char) (ys : List char) :
    mlstring.compare (implode (x :: xs)) (implode (x :: ys)) = mlstring.compare (implode xs) (implode ys) := by replayed

/- HOL4: str_cmp b cmp (implode (STRING x xs)) (implode (STRING x ys)) ⇔ str_cmp b cmp (implode xs) (implode ys) -/
theorem str_cmp_cons (b : Prop) (cmp : opb) (x : char) (xs : List char) (ys : List char) :
    str_cmp b cmp (implode (x :: xs)) (implode (x :: ys)) = str_cmp b cmp (implode xs) (implode ys) := by
  hol4 ⟨⟩ (Cases_on b
  \\ Cases_on cmp
  \\ gvs [semanticPrimitives.str_cmp_def, mlstring.fast_lt_def, mlstring.fast_gt_def, mlstring.fast_le_def, mlstring.fast_ge_def, mlstring.mlstring_lt_def, mlstring.mlstring_gt_def, mlstring.mlstring_le_def, mlstring.mlstring_ge_def]
  \\ simp_ [compare_same, GREATER_DEF, GREATER_EQ])

/- HOL4: ∀vals1 vals2.
    LENGTH vals1 = LENGTH vals2 ∧ good_dimindex (:α) ⇒
    ∃r1 r2.
      find_diff vals1 vals2 (n2w l) (n2w l) = (r1,r2) ∧
      (str_cmp T cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) ⇔ num_cmp cmp (w2n r1) (w2n r2)) -/
theorem find_diff_str_cmp_thm1 {α : Type} [Nonempty α] (l : Nat) (cmp : opb) (vals1 : List (word (Fin (8 : Nat)))) (vals2 : List (word (Fin (8 : Nat)))) :
    LENGTH vals1 = LENGTH vals2 ∧ good_dimindex α →
      ∃ (r1 : word α),
        ∃ (r2 : word α),
          find_diff vals1 vals2 (n2w l) (n2w l) = (r1, r2) ∧
            str_cmp True cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) =
              semanticPrimitives.num_cmp cmp (w2n r1) (w2n r2) := by replayed

/- HOL4: MIN (SUC m) (SUC n) = SUC (MIN m n) -/
theorem MIN_SUC_SUC (m : Nat) (n : Nat) : MIN (Nat.succ m) (Nat.succ n) = Nat.succ (MIN m n) := by
  hol4 ⟨⟩ (rw_ [MIN_DEF])

/- HOL4: ∀k vals1 vals2 l1 l2.
    Abbrev (l1 = LENGTH vals1 + 2 ** shift (dimindex (:α))) ∧ Abbrev (l2 = LENGTH vals2 + 2 ** shift (dimindex (:α))) ∧
    k + l1 < dimword (:α) ∧ k + l2 < dimword (:α) ∧ good_dimindex (:α) ⇒
    ∃r1 r2.
      find_diff (TAKE (MIN (LENGTH vals1) (LENGTH vals2)) vals1) (TAKE (MIN (LENGTH vals1) (LENGTH vals2)) vals2)
        (n2w (k + l1)) (n2w (k + l2)) = (r1,r2) ∧
      (str_cmp F cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) ⇔ num_cmp cmp (w2n r1) (w2n r2)) -/
theorem find_diff_str_cmp_thm2 {α : Type} [Nonempty α] (cmp : opb) (k : Nat) (vals1 : List (word (Fin (8 : Nat)))) (vals2 : List (word (Fin (8 : Nat)))) (l1 : Nat) (l2 : Nat) :
    Abbrev (l1 = LENGTH vals1 + ((2 : Nat) : Nat) ^ word_shift (dimindex α)) ∧
        Abbrev (l2 = LENGTH vals2 + ((2 : Nat) : Nat) ^ word_shift (dimindex α)) ∧
          k + l1 < dimword α ∧ k + l2 < dimword α ∧ good_dimindex α →
      ∃ (r1 : word α),
        ∃ (r2 : word α),
          find_diff (TAKE (MIN (LENGTH vals1) (LENGTH vals2)) vals1) (TAKE (MIN (LENGTH vals1) (LENGTH vals2)) vals2)
                (n2w (k + l1)) (n2w (k + l2)) =
              (r1, r2) ∧
            str_cmp False cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) =
              semanticPrimitives.num_cmp cmp (w2n r1) (w2n r2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
  lookup p1 refs = SOME (ByteArray fl1 vals1) ∧ lookup p2 refs = SOME (ByteArray fl2 vals2) ∧ good_dimindex (:α) ⇒
  ∃w1 a1 w2 a2 x1 m1 r1 r2.
    v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧
    word_str_cmp b a1 a2 dm m be c = SOME (r1,r2) ∧
    (str_cmp b cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) ⇔ num_cmp cmp (w2n r1) (w2n r2)) -/
theorem memory_rel_str_cmp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl1 : Prop) (p1 : Nat) (v1 : word_loc α) (bl2 : Prop) (p2 : Nat) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl1 : Prop) (vals1 : List (word (Fin (8 : Nat)))) (fl2 : Prop) (vals2 : List (word (Fin (8 : Nat)))) (b : Prop) (cmp : opb) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray fl1 vals1) ∧
          lookup p2 refs = some (bvlSem.ByteArray fl2 vals2) ∧ good_dimindex α →
      ∃ (w1 : word α),
        ∃ (a1 : word α),
          ∃ (w2 : word α),
            ∃ (a2 : word α),
              ∃ (x1 : β),
                ∃ (m1 : γ),
                  ∃ (r1 : word α),
                    ∃ (r2 : word α),
                      v1 = Word w1 ∧
                        v2 = Word w2 ∧
                          get_real_addr c st w1 = some a1 ∧
                            get_real_addr c st w2 = some a2 ∧
                              word_str_cmp b a1 a2 dm m be c = some (r1, r2) ∧
                                str_cmp b cmp (implode (MAP (CHR ∘ w2n) vals1)) (implode (MAP (CHR ∘ w2n) vals2)) =
                                  semanticPrimitives.num_cmp cmp (w2n r1) (w2n r2) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ⇒ (c.be ⇔ be) -/
theorem memory_rel_be {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars → data_to_word.recordtype.config.seldef.be c = be := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [memory_rel_def, word_ml_inv_def, abs_ml_inv_def, bc_stack_ref_inv_def, be_ok_def])

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word w1)::(Number i2,Word w2)::vars) ∧ good_dimindex (:α) ⇒
  word_num_cmp c st dm m w1 w2 = SOME (word_cmp_res i1 i2) -/
theorem memory_rel_Number_word_num_cmp {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word α) (i2 : Int) (w2 : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word w1) :: (v.Number i2, Word w2) :: vars) ∧ good_dimindex α →
      word_num_cmp c st dm m w1 w2 = some (word_cmp_res i1 i2) := by replayed

/- HOL4: word_cmp_res (compare_int i j) 0 = word_cmp_res i j -/
theorem word_cmp_res_compare_int {α : Type} [Nonempty α] (i : Int) (j : Int) :
    (word_cmp_res (compare_int i j) (int_of_num 0) : word α) = word_cmp_res i j := by
  hol4 ⟨⟩ (rw_ [word_cmp_res_def, semanticPrimitives.compare_int_def]
  \\ decide_tac)

/- HOL4: (∀c st dm m l ck w1 w2 x0 l1 ck1. word_eq c st dm m l ck w1 w2 = SOME (x0,l1,ck1) ⇒ l1 ≤ l ∧ ck1 ≤ ck) ∧
  ∀c st dm m l ck w a1 a2 x0 l1 ck1. word_eq_list c st dm m l ck w a1 a2 = SOME (x0,l1,ck1) ⇒ l1 ≤ l ∧ ck1 ≤ ck -/
theorem word_eq_LESS_EQ {α : Type} [Nonempty α] :
    (∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (w1 w2 x0 : word α) (l1 ck1 : Nat), word_eq c st dm m l ck w1 w2 = some (x0, l1, ck1) → l1 ≤ l ∧ ck1 ≤ ck) ∧
      ∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (w a1 a2 x0 : word α) (l1 ck1 : Nat), word_eq_list c st dm m l ck w a1 a2 = some (x0, l1, ck1) → l1 ≤ l ∧ ck1 ≤ ck := by replayed

/- HOL4: fix_clock ck l (word_eq c st dm m l ck w1 w2) = word_eq c st dm m l ck w1 w2 -/
theorem fix_clock_word_eq {α : Type} [Nonempty α] (ck : Nat) (l : Nat) (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (w1 : word α) (w2 : word α) :
    fix_clock ck l (word_eq c st dm m l ck w1 w2) = word_eq c st dm m l ck w1 w2 := by
  hol4 ⟨⟩ (Cases_on (word_eq c st dm m l ck w1 w2)
  \\ fs [fix_clock_def]
  \\ PairCases_on x
  \\ fs []
  \\ fs [fix_clock_def]
  \\ rw_ []
  \\ imp_res_tac word_eq_LESS_EQ
  \\ fs [])

/- HOL4: (∀w2 w1 st m l dm ck c.
     word_eq c st dm m l ck w1 w2 =
     if w1 = w2 then SOME (1w,l,ck)
     else if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then SOME (word_cmp_res (w2i w1) (w2i w2),l,ck)
     else if ¬word_bit 0 w1 then
       case word_header c st w2 dm m of
         NONE => NONE
       | SOME (a2,h2) =>
         if h2 && 12w = 0w then
           SOME
             (if decode_length c h2 = 0w then word_cmp_res (&w2n (w1 ⋙ 1)) (&w2n ((h2 && tag_mask c) ⋙ 4)) else 0w,l,ck)
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)
     else if ¬word_bit 0 w2 then
       case word_header c st w1 dm m of
         NONE => NONE
       | SOME (a1,h1) =>
         if h1 && 12w = 0w then SOME (2w,l,ck)
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)
     else
       case (word_header c st w1 dm m,word_header c st w2 dm m) of
         (NONE,v7) => NONE
       | (SOME v11,NONE) => NONE
       | (SOME (a1,h1),SOME (a2,h2)) =>
         if h1 && 12w = 0w then
           if word_is_clos c h1 then SOME (1w,l,ck)
           else if h1 = h2 then
             if l = 0 then NONE
             else word_eq_list c st dm m (l − 1) ck (decode_length c h1) (a1 + bytes_in_word) (a2 + bytes_in_word)
           else
             (let
                tag1 = (h1 && tag_mask c) ⋙ 4;
                tag2 = (h2 && tag_mask c) ⋙ 4;
                len1 = decode_length c h1;
                len2 = decode_length c h2
              in
                SOME
                  (if ¬(tag1 <₊ 10w) ∧ tag1 && 1w = 0w then 2w
                   else if tag1 = tag2 then word_cmp_res (&w2n len1) (&w2n len2)
                   else if len1 = 0w then 0w
                   else if len2 = 0w then 2w
                   else word_cmp_res (&w2n tag1) (&w2n tag2),l,ck))
         else if ¬word_bit 2 h1 then SOME (2w,l,ck)
         else if ¬word_bit 3 h1 then
           if word_bit 4 h1 then SOME (2w,l,ck)
           else if l ≤ dimword (:α) then NONE
           else
             OPTION_MAP (λ(r1,r2). (word_cmp_res (&w2n r1) (&w2n r2),l − dimword (:α),ck))
               (word_str_cmp F a1 a2 dm m c.be c)
         else if h1 && tag_mask c = n2w (4 * word64_tag) then
           if a1 + bytes_in_word ∉ dm ∨ a2 + bytes_in_word ∉ dm then NONE
           else
             case (m (a1 + bytes_in_word),m (a2 + bytes_in_word)) of
               (Word p1,Word p2) =>
                 if p1 = p2 ∧ c.arch_width = Arch32 then
                   if a1 + 2w * bytes_in_word ∉ dm ∨ a2 + 2w * bytes_in_word ∉ dm then NONE
                   else
                     case (m (a1 + 2w * bytes_in_word),m (a2 + 2w * bytes_in_word)) of
                       (Word q1,Word q2) => SOME (word_cmp_res (&w2n q1) (&w2n q2),l,ck)
                     | (Word q1,Loc v14 v15) => NONE
                     | (Loc v8 v9,v3) => NONE
                 else SOME (word_cmp_res (&w2n p1) (&w2n p2),l,ck)
             | (Word p1,Loc v20 v21) => NONE
             | (Loc v12 v13,v5) => NONE
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)) ∧
  ∀w st m l dm ck c a2 a1.
    word_eq_list c st dm m l ck w a1 a2 =
    if w = 0w then SOME (1w,l,ck)
    else if a1 ∉ dm ∨ a2 ∉ dm ∨ l = 0 ∨ ck = 0 then NONE
    else
      case (m a1,m a2) of
        (Word w1,Word w2) =>
          (case word_eq c st dm m (l − 1) (ck − 1) w1 w2 of
             NONE => NONE
           | SOME (x,l',ck'') =>
             if x ≠ 1w then SOME (x,l',ck)
             else if l' = 0 then NONE
             else word_eq_list c st dm m (l' − 1) ck (w − 1w) (a1 + bytes_in_word) (a2 + bytes_in_word))
      | (Word w1,Loc v16 v17) => NONE
      | (Loc v10 v11,v5) => NONE -/
theorem word_eq_def {α : Type} [Nonempty α] :
    (∀ (w2 w1 : word α) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (l : Nat) (dm : word α → Prop)
        (ck : Nat) (c : config),
        word_eq c st dm m l ck w1 w2 =
          if w1 = w2 then some (n2w 1, l, ck)
          else
            if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then some (word_cmp_res (w2i w1) (w2i w2), l, ck)
            else
              if ¬word_bit 0 w1 then
                match word_header c st w2 dm m with
                | none => none
                | some v =>
                  match v with
                  | (_, h2) =>
                    if word_and h2 (n2w 12) = n2w 0 then
                      some
                        (if decode_length c h2 = n2w 0 then
                            word_cmp_res (int_of_num (w2n (word_lsr w1 1)))
                              (int_of_num (w2n (word_lsr (word_and h2 (tag_mask c)) 4)))
                          else n2w 0,
                          l, ck)
                    else
                      if l ≤ dimword α then none
                      else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
              else
                if ¬word_bit 0 w2 then
                  match word_header c st w1 dm m with
                  | none => none
                  | some v =>
                    match v with
                    | (_, h1) =>
                      if word_and h1 (n2w 12) = n2w 0 then some (n2w 2, l, ck)
                      else
                        if l ≤ dimword α then none
                        else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
                else
                  match (word_header c st w1 dm m, word_header c st w2 dm m) with
                  | (v6, v7) =>
                    match v6 with
                    | none => none
                    | some v11 =>
                      match v7 with
                      | none => none
                      | some v17 =>
                        match v17 with
                        | (a2, h2) =>
                          match v11 with
                          | (a1, h1) =>
                            if word_and h1 (n2w 12) = n2w 0 then
                              if word_is_clos c h1 then some (n2w 1, l, ck)
                              else
                                if h1 = h2 then
                                  if l = 0 then none
                                  else
                                    word_eq_list c st dm m (l - 1) ck (decode_length c h1) (word_add a1 bytes_in_word)
                                      (word_add a2 bytes_in_word)
                                else
                                  let tag1 := word_lsr (word_and h1 (tag_mask c)) 4;
                                  let tag2 := word_lsr (word_and h2 (tag_mask c)) 4;
                                  let len1 := decode_length c h1;
                                  let len2 := decode_length c h2;
                                  some
                                    (if ¬word_lo tag1 (n2w 10) ∧ word_and tag1 (n2w 1) = n2w 0 then n2w 2
                                      else
                                        if tag1 = tag2 then word_cmp_res (int_of_num (w2n len1)) (int_of_num (w2n len2))
                                        else
                                          if len1 = n2w 0 then n2w 0
                                          else
                                            if len2 = n2w 0 then n2w 2
                                            else word_cmp_res (int_of_num (w2n tag1)) (int_of_num (w2n tag2)),
                                      l, ck)
                            else
                              if ¬word_bit 2 h1 then some (n2w 2, l, ck)
                              else
                                if ¬word_bit 3 h1 then
                                  if word_bit 4 h1 then some (n2w 2, l, ck)
                                  else
                                    if l ≤ dimword α then none
                                    else
                                      OPTION_MAP
                                        (fun (r1, r2) =>
                                          (word_cmp_res (int_of_num (w2n r1)) (int_of_num (w2n r2)), l - dimword α, ck))
                                        (word_str_cmp False a1 a2 dm m (data_to_word.recordtype.config.seldef.be c) c)
                                else
                                  if word_and h1 (tag_mask c) = n2w (4 * word64_tag) then
                                    if ¬IN (word_add a1 bytes_in_word) dm ∨ ¬IN (word_add a2 bytes_in_word) dm then none
                                    else
                                      match (m (word_add a1 bytes_in_word), m (word_add a2 bytes_in_word)) with
                                      | (v4, v5) =>
                                        match v4 with
                                        | .Word p1 =>
                                          (match v5 with
                                          | .Word p2 =>
                                            (if p1 = p2 ∧ data_to_word.recordtype.config.seldef.arch_width c = Arch32 then
                                              if
                                                  ¬IN (word_add a1 (word_mul (n2w 2) bytes_in_word)) dm ∨
                                                    ¬IN (word_add a2 (word_mul (n2w 2) bytes_in_word)) dm then
                                                none
                                              else
                                                match
                                                  (m (word_add a1 (word_mul (n2w 2) bytes_in_word)),
                                                    m (word_add a2 (word_mul (n2w 2) bytes_in_word))) with
                                                | (v2, v3) =>
                                                  match v2 with
                                                  | .Word q1 =>
                                                    (match v3 with
                                                    | .Word q2 =>
                                                      some
                                                        (word_cmp_res (int_of_num (w2n q1)) (int_of_num (w2n q2)), l, ck)
                                                    | .Loc _ _ => none)
                                                  | .Loc _ _ => none
                                            else some (word_cmp_res (int_of_num (w2n p1)) (int_of_num (w2n p2)), l, ck))
                                          | .Loc _ _ => none)
                                        | .Loc _ _ => none
                                  else
                                    if l ≤ dimword α then none
                                    else
                                      OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)) ∧
      ∀ (w : word α) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (l : Nat) (dm : word α → Prop)
        (ck : Nat) (c : config) (a2 a1 : word α),
        word_eq_list c st dm m l ck w a1 a2 =
          if w = n2w 0 then some (n2w 1, l, ck)
          else
            if ¬IN a1 dm ∨ ¬IN a2 dm ∨ l = 0 ∨ ck = 0 then none
            else
              match (m a1, m a2) with
              | (v4, v5) =>
                match v4 with
                | .Word w1 =>
                  (match v5 with
                  | .Word w2 =>
                    (match word_eq c st dm m (l - 1) (ck - 1) w1 w2 with
                    | none => none
                    | some v =>
                      match v with
                      | (x, v2) =>
                        match v2 with
                        | (l', _) =>
                          if ¬x = n2w 1 then some (x, l', ck)
                          else
                            if l' = 0 then none
                            else
                              word_eq_list c st dm m (l' - 1) ck (word_sub w (n2w 1)) (word_add a1 bytes_in_word)
                                (word_add a2 bytes_in_word))
                  | .Loc _ _ => none)
                | .Loc _ _ => none := by
  exact word_eq_eqn

/- HOL4: ∀P0 P1.
    (∀c st dm m l ck w1 w2.
       (∀v6 v7 v11 v17 a2 h2 a1 h1.
          w1 ≠ w2 ∧ ¬(¬word_bit 0 w1 ∧ ¬word_bit 0 w2) ∧ word_bit 0 w1 ∧ word_bit 0 w2 ∧
          (word_header c st w1 dm m,word_header c st w2 dm m) = (v6,v7) ∧ v6 = SOME v11 ∧ v7 = SOME v17 ∧
          v17 = (a2,h2) ∧ v11 = (a1,h1) ∧ h1 && 12w = 0w ∧ ¬word_is_clos c h1 ∧ h1 = h2 ∧ l ≠ 0 ⇒
          P1 c st dm m (l − 1) ck (decode_length c h1) (a1 + bytes_in_word) (a2 + bytes_in_word)) ⇒
       P0 c st dm m l ck w1 w2) ∧
    (∀c st dm m l ck w a1 a2.
       (∀v4 v5 w1 w2 v x v2 l' ck''.
          w ≠ 0w ∧ ¬(a1 ∉ dm ∨ a2 ∉ dm ∨ l = 0 ∨ ck = 0) ∧ (m a1,m a2) = (v4,v5) ∧ v4 = Word w1 ∧ v5 = Word w2 ∧
          word_eq c st dm m (l − 1) (ck − 1) w1 w2 = SOME v ∧ v = (x,v2) ∧ v2 = (l',ck'') ∧ x = 1w ∧ l' ≠ 0 ⇒
          P1 c st dm m (l' − 1) ck (w − 1w) (a1 + bytes_in_word) (a2 + bytes_in_word)) ∧
       (∀v4 v5 w1 w2.
          w ≠ 0w ∧ ¬(a1 ∉ dm ∨ a2 ∉ dm ∨ l = 0 ∨ ck = 0) ∧ (m a1,m a2) = (v4,v5) ∧ v4 = Word w1 ∧ v5 = Word w2 ⇒
          P0 c st dm m (l − 1) (ck − 1) w1 w2) ⇒
       P1 c st dm m l ck w a1 a2) ⇒
    (∀v0 v1 v2 v3 v4 v5 v6 v7. P0 v0 v1 v2 v3 v4 v5 v6 v7) ∧ ∀v0 v1 v2 v3 v4 v5 v6 v7 v8. P1 v0 v1 v2 v3 v4 v5 v6 v7 v8 -/
theorem word_eq_ind {α : Type} [Nonempty α] (P0 : config → fmap store_name (word_loc α) → (word α → Prop) → (word α → word_loc α) → Nat → Nat → word α → word α → Prop) (P1 : config →
  fmap store_name (word_loc α) → (word α → Prop) → (word α → word_loc α) → Nat → Nat → word α → word α → word α → Prop) :
    ((∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
          (w1 w2 : word α),
          (∀ (v6 v7 : Option (word α × word α)) (v11 v17 : word α × word α) (a2 h2 a1 h1 : word α),
              ¬w1 = w2 ∧
                  ¬(¬word_bit 0 w1 ∧ ¬word_bit 0 w2) ∧
                    word_bit 0 w1 ∧
                      word_bit 0 w2 ∧
                        (word_header c st w1 dm m, word_header c st w2 dm m) = (v6, v7) ∧
                          v6 = some v11 ∧
                            v7 = some v17 ∧
                              v17 = (a2, h2) ∧
                                v11 = (a1, h1) ∧ word_and h1 (n2w 12) = n2w 0 ∧ ¬word_is_clos c h1 ∧ h1 = h2 ∧ ¬l = 0 →
                P1 c st dm m (l - 1) ck (decode_length c h1) (word_add a1 bytes_in_word) (word_add a2 bytes_in_word)) →
            P0 c st dm m l ck w1 w2) ∧
        ∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
          (w a1 a2 : word α),
          ((∀ (v4 v5 : word_loc α) (w1 w2 : word α) (v : word α × Nat × Nat) (x : word α) (v2 : Nat × Nat)
                (l' ck'' : Nat),
                ¬w = n2w 0 ∧
                    ¬(¬IN a1 dm ∨ ¬IN a2 dm ∨ l = 0 ∨ ck = 0) ∧
                      (m a1, m a2) = (v4, v5) ∧
                        v4 = Word w1 ∧
                          v5 = Word w2 ∧
                            word_eq c st dm m (l - 1) (ck - 1) w1 w2 = some v ∧
                              v = (x, v2) ∧ v2 = (l', ck'') ∧ x = n2w 1 ∧ ¬l' = 0 →
                  P1 c st dm m (l' - 1) ck (word_sub w (n2w 1)) (word_add a1 bytes_in_word) (word_add a2 bytes_in_word)) ∧
              ∀ (v4 v5 : word_loc α) (w1 w2 : word α),
                ¬w = n2w 0 ∧
                    ¬(¬IN a1 dm ∨ ¬IN a2 dm ∨ l = 0 ∨ ck = 0) ∧ (m a1, m a2) = (v4, v5) ∧ v4 = Word w1 ∧ v5 = Word w2 →
                  P0 c st dm m (l - 1) (ck - 1) w1 w2) →
            P1 c st dm m l ck w a1 a2) →
      (∀ (v0 : config) (v1 : fmap store_name (word_loc α)) (v2 : word α → Prop) (v3 : word α → word_loc α) (v4 v5 : Nat)
          (v6 v7 : word α), P0 v0 v1 v2 v3 v4 v5 v6 v7) ∧
        ∀ (v0 : config) (v1 : fmap store_name (word_loc α)) (v2 : word α → Prop) (v3 : word α → word_loc α) (v4 v5 : Nat)
          (v6 v7 v8 : word α), P1 v0 v1 v2 v3 v4 v5 v6 v7 v8 := by replayed

/- HOL4: good_dimindex (:α) ⇒ (12w && x1 = 0w ⇔ ¬word_bit 2 x1 ∧ ¬word_bit 3 x1) -/
theorem bit_pattern_1100 {α : Type} [Nonempty α] (x1 : word α) :
    good_dimindex α → (word_and (n2w 12) x1 = n2w 0) = (¬word_bit 2 x1 ∧ ¬word_bit 3 x1) := by replayed
attribute [hol_ss] bit_pattern_1100

/- HOL4: (∀c st dm m l ck a1 a2 res l' ck1 n.
     word_eq c st dm m l ck a1 a2 = SOME (res,l',ck1) ⇒ word_eq c st dm m l (ck + n) a1 a2 = SOME (res,l',ck1 + n)) ∧
  ∀c st dm m l ck w a1 a2 res l' ck1 n.
    word_eq_list c st dm m l ck w a1 a2 = SOME (res,l',ck1) ⇒
    word_eq_list c st dm m l (ck + n) w a1 a2 = SOME (res,l',ck1 + n) -/
theorem word_eq_add_clock {α : Type} [Nonempty α] :
    (∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (a1 a2 res : word α) (l' ck1 n : Nat),
        word_eq c st dm m l ck a1 a2 = some (res, l', ck1) →
          word_eq c st dm m l (ck + n) a1 a2 = some (res, l', ck1 + n)) ∧
      ∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (w a1 a2 res : word α) (l' ck1 n : Nat),
        word_eq_list c st dm m l ck w a1 a2 = some (res, l', ck1) →
          word_eq_list c st dm m l (ck + n) w a1 a2 = some (res, l', ck1 + n) := by replayed

/- HOL4: (∀c st dm m l ck a1 a2 res l' ck1 n.
     word_eq c st dm m l ck a1 a2 = SOME (res,l',ck1) ⇒
     word_eq c st dm m l (MAX ck n) a1 a2 = SOME (res,l',ck1 + (n − ck))) ∧
  ∀c st dm m l ck w a1 a2 res l' ck1 n.
    word_eq_list c st dm m l ck w a1 a2 = SOME (res,l',ck1) ⇒
    word_eq_list c st dm m l (MAX ck n) w a1 a2 = SOME (res,l',ck1 + (n − ck)) -/
theorem word_eq_max_clock {α : Type} [Nonempty α] :
    (∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (a1 a2 res : word α) (l' ck1 n : Nat),
        word_eq c st dm m l ck a1 a2 = some (res, l', ck1) →
          word_eq c st dm m l (MAX ck n) a1 a2 = some (res, l', ck1 + (n - ck))) ∧
      ∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat)
        (w a1 a2 res : word α) (l' ck1 n : Nat),
        word_eq_list c st dm m l ck w a1 a2 = some (res, l', ck1) →
          word_eq_list c st dm m l (MAX ck n) w a1 a2 = some (res, l', ck1 + (n - ck)) := by replayed

/- HOL4: (∀x y.
     word_eq c st dm m l (MIN a b) a1 a2 = SOME (res,l',ck1) ⇒
     ∃ck1'. word_eq c st dm m l (MIN (MAX a x) (MAX b y)) a1 a2 = SOME (res,l',ck1')) ∧
  ∀x y.
    word_eq_list c st dm m l (MIN a b) w a1 a2 = SOME (res,l',ck1) ⇒
    ∃ck1'. word_eq_list c st dm m l (MIN (MAX a x) (MAX b y)) w a1 a2 = SOME (res,l',ck1') -/
theorem word_eq_min_max_clock {α : Type} [Nonempty α] (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l : Nat) (a : Nat) (b : Nat) (a1 : word α) (a2 : word α) (res : word α) (l' : Nat) (ck1 : Nat) (w : word α) :
    (∀ (x y : Nat),
        word_eq c st dm m l (MIN a b) a1 a2 = some (res, l', ck1) →
          ∃ ck1', word_eq c st dm m l (MIN (MAX a x) (MAX b y)) a1 a2 = some (res, l', ck1')) ∧
      ∀ (x y : Nat),
        word_eq_list c st dm m l (MIN a b) w a1 a2 = some (res, l', ck1) →
          ∃ ck1', word_eq_list c st dm m l (MIN (MAX a x) (MAX b y)) w a1 a2 = some (res, l', ck1') := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts1 t1 v1,Word w1)::vars) ∧ word_bit 0 w1 ∧ get_real_addr c st w1 = SOME a' ∧ m a' = Word x' ∧ good_dimindex (:α) ⇒
  (isClos t1 v1 ⇔ word_is_clos c x') -/
theorem memory_rel_isClos {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts1 : Nat) (t1 : Nat) (v1 : List v) (w1 : word α) (vars : List (v × word_loc α)) (a' : word α) (x' : word α) :
    memory_rel c be ts refs sp st m dm ((v.Block ts1 t1 v1, Word w1) :: vars) ∧
        word_bit 0 w1 ∧ get_real_addr c st w1 = some a' ∧ m a' = Word x' ∧ good_dimindex α →
      isClos t1 v1 = word_is_clos c x' := by replayed

/- HOL4: ∀n. memory_rel c be ts refs sp st m dm ((Block ts1 t1 v1,Word w1)::vars) ∧ word_bit 0 w1 ∧ get_real_addr c st w1 = SOME a ∧ good_dimindex (:α) ⇒
      memory_rel c be ts refs sp st m dm (eq_explode (a + bytes_in_word) m dm (TAKE n v1) ++ (Block ts1 t1 v1,Word w1)::vars) ∧
      eq_assum (a + bytes_in_word) m dm (TAKE n v1) -/
theorem memory_rel_Block_explode_lemma {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts1 : Nat) (t1 : Nat) (v1 : List v) (w1 : word α) (vars : List (v × word_loc α)) (a : word α) (n : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Block ts1 t1 v1, Word w1) :: vars) ∧
        word_bit 0 w1 ∧ get_real_addr c st w1 = some a ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm
          (APPEND (eq_explode (word_add a bytes_in_word) m dm (TAKE n v1)) ((v.Block ts1 t1 v1, Word w1) :: vars)) ∧
        eq_assum (word_add a bytes_in_word) m dm (TAKE n v1) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block ts1 t1 v1,Word w1)::vars) ∧ word_bit 0 w1 ∧
  get_real_addr c st w1 = SOME a ∧ good_dimindex (:α) ⇒
  memory_rel c be ts refs sp st m dm (eq_explode (a + bytes_in_word) m dm v1 ++ vars) ∧
  eq_assum (a + bytes_in_word) m dm v1 -/
theorem memory_rel_Block_explode {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ts1 : Nat) (t1 : Nat) (v1 : List v) (w1 : word α) (vars : List (v × word_loc α)) (a : word α) :
    memory_rel c be ts refs sp st m dm ((v.Block ts1 t1 v1, Word w1) :: vars) ∧
        word_bit 0 w1 ∧ get_real_addr c st w1 = some a ∧ good_dimindex α →
      memory_rel c be ts refs sp st m dm (APPEND (eq_explode (word_add a bytes_in_word) m dm v1) vars) ∧
        eq_assum (word_add a bytes_in_word) m dm v1 := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,Loc n k)::vars) ∧ (∀ptr. v1 ≠ RefPtr F ptr) ⇒ v1 = CodePtr n -/
theorem memory_rel_Loc {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (n : Nat) (k : Nat) (vars : List (v × word_loc α)) :
    (memory_rel c be ts refs sp st m dm ((v1, Loc n k) :: vars) ∧ ∀ (ptr : Nat), ¬v1 = v.RefPtr False ptr) →
      v1 = v.CodePtr n := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,Word w)::vars) ∧ lookup p refs = SOME (ByteArray fl vals) ∧
  good_dimindex (:α) ∧ get_real_addr c st w = SOME a ⇒
  ∃x frame.
    m a = Word x ∧
    (word_list (a + bytes_in_word) (MAP Word (write_bytes vals (REPLICATE (w2n (decode_length c x)) 0w) be)) * frame)
      (fun2set (m,dm)) ∧ w2n (decode_length c x) < dimword (:α) ∧
    w2n (decode_length c x) = LENGTH vals DIV (dimindex (:α) DIV 8) + 1 -/
theorem memory_rel_ByteArray_words_IMP {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (w : word α) (vars : List (v × word_loc α)) (fl : Prop) (vals : List (word (Fin 8))) (a : word α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p, Word w) :: vars) ∧
        lookup p refs = some (bvlSem.ByteArray fl vals) ∧ good_dimindex α ∧ get_real_addr c st w = some a →
      ∃ x frame,
        m a = Word x ∧
          STAR
              (word_list (word_add a bytes_in_word)
                (MAP Word (write_bytes vals (REPLICATE (w2n (decode_length c x)) (n2w 0)) be)))
              frame (fun2set (m, dm)) ∧
            w2n (decode_length c x) < dimword α ∧ w2n (decode_length c x) = LENGTH vals / (dimindex α / 8) + 1 := by replayed

/- HOL4: a < b ∧ a' < b ∧ a + b * c = a' + b * c' ⇒ a = a' ∧ c = c' -/
theorem poly_inj_lemma (a : Nat) (b : Nat) (a' : Nat) (c : Nat) (c' : Nat) :
    a < b ∧ a' < b ∧ a + b * c = a' + b * c' → a = a' ∧ c = c' := by replayed

/- HOL4: ∀x y. LENGTH x = LENGTH y ⇒ (mw2n x = mw2n y ⇔ x = y) -/
theorem mw2n_inj {α : Type} [Nonempty α] (x : List (word α)) (y : List (word α)) :
    LENGTH x = LENGTH y → (mw2n x = mw2n y) = (x = y) := by replayed

/- HOL4: good_dimindex (:α) ⇒
  ∀ws bs1 bs2.
    LENGTH bs1 = LENGTH bs2 ∧ LENGTH bs1 ≤ LENGTH ws * (dimindex (:α) DIV 8) ∧
    LENGTH ws ≤ LENGTH bs1 DIV (dimindex (:α) DIV 8) + 1 ⇒
    (write_bytes bs1 ws be = write_bytes bs2 ws be ⇔ bs1 = bs2) -/
theorem write_bytes_inj {α : Type} [Nonempty α] (be : Prop) :
    good_dimindex α →
      ∀ (ws : List (word α)) (bs1 bs2 : List (word (Fin 8))),
        LENGTH bs1 = LENGTH bs2 ∧
            LENGTH bs1 ≤ LENGTH ws * (dimindex α / 8) ∧ LENGTH ws ≤ LENGTH bs1 / (dimindex α / 8) + 1 →
          (write_bytes bs1 ws be = write_bytes bs2 ws be) = (bs1 = bs2) := by replayed

/- HOL4: MIN a b + c = MIN (a + c) (b + c) -/
theorem MIN_ADD (a : Nat) (b : Nat) (c : Nat) : MIN a b + c = MIN (a + c) (b + c) := by
  unfold MIN
  split <;> split <;> omega

/- HOL4: MIN a b − c = MIN (a − c) (b − c) -/
theorem MIN_SUB (a : Nat) (b : Nat) (c : Nat) : MIN a b - c = MIN (a - c) (b - c) := by
  hol4 ⟨⟩ (rw_ [MIN_DEF])

/- HOL4: MAX a b + c = MAX (a + c) (b + c) -/
theorem MAX_ADD (a : Nat) (b : Nat) (c : Nat) : MAX a b + c = MAX (a + c) (b + c) := by
  unfold MAX
  split <;> split <;> omega

/- HOL4: MAX a b − c = MAX (a − c) (b − c) -/
theorem MAX_SUB (a : Nat) (b : Nat) (c : Nat) : MAX a b - c = MAX (a - c) (b - c) := by
  hol4 ⟨⟩ (rw_ [MAX_DEF])

/- HOL4: (∀refs v1 v2 b. do_cmp refs v1 v2 = Cmp_val b ⇔ ∃n. vb_cmp_size refs v1 v2 = SOME (n,b)) ∧
  ∀refs v1 v2 b. do_cmp_list refs v1 v2 = Cmp_val b ⇔ ∃n. vb_cmp_size_list refs v1 v2 = SOME (n,b) -/
theorem do_cmp_IFF_vb_cmp_size {α : Type} [Nonempty α] :
    (∀ (refs : spt (ref α)) (v1 v2 : v) (b : Int),
        (do_cmp refs v1 v2 = Cmp_val b) = ∃ n, vb_cmp_size refs v1 v2 = some (n, b)) ∧
      ∀ (refs : spt (ref α)) (v1 v2 : List v) (b : Int),
        (do_cmp_list refs v1 v2 = Cmp_val b) = ∃ n, vb_cmp_size_list refs v1 v2 = some (n, b) := by replayed

/- HOL4: do_cmp refs v1 v2 = Cmp_val b ⇒ ∃n. vb_cmp_size refs v1 v2 = SOME (n,b) -/
theorem do_cmp_IMP_vb_cmp_size {α : Type} [Nonempty α] (refs : spt (ref α)) (v1 : v) (v2 : v) (b : Int) :
    do_cmp refs v1 v2 = Cmp_val b → ∃ n, vb_cmp_size refs v1 v2 = some (n, b) := by
  hol4 ⟨⟩ (simp_ [do_cmp_IFF_vb_cmp_size])

/- HOL4: vb_cmp_size refs v1 v2 = SOME (n,b) ⇒ do_cmp refs v1 v2 = Cmp_val b -/
theorem vb_cmp_size_IMP_do_cmp {α : Type} [Nonempty α] (refs : spt (ref α)) (v1 : v) (v2 : v) (n : Nat) (b : Int) :
    vb_cmp_size refs v1 v2 = some (n, b) → do_cmp refs v1 v2 = Cmp_val b := by
  hol4 ⟨⟩ (metis_tac [do_cmp_IFF_vb_cmp_size])

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,x1)::(v2,x1)::vars) ∧ vb_cmp_size refs v1 v2 = SOME (n,b) ∧ good_dimindex (:α) ⇒
  b = 0 -/
theorem memory_rel_ptr_vb_eq {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (x1 : word_loc α) (v2 : v) (vars : List (v × word_loc α)) (n : Nat) (b : Int) :
    memory_rel c be ts refs sp st m dm ((v1, x1) :: (v2, x1) :: vars) ∧
        vb_cmp_size refs v1 v2 = some (n, b) ∧ good_dimindex α →
      b = int_of_num 0 := by
  hol4 ⟨⟩ (rw_ []
  \\ (drule vb_cmp_size_IMP_do_cmp \\ disch_then assume_tac)
  \\ drule_all memory_rel_ptr_eq
  \\ gvs [])

/- HOL4: good_dimindex (:α) ∧ tag < dimword (:α) DIV 4 ⇒ w2i (n2w (2 * tag)) = 2 * &tag ∧ w2n (n2w (2 * tag) ⋙ 1) = tag -/
theorem small_tag_decode {α : Type} [Nonempty α] (tag : Nat) :
    good_dimindex α ∧ tag < dimword α / (4 : Nat) →
      w2i (n2w ((2 : Nat) * tag) : word α) = int_of_num 2 * int_of_num tag ∧
        w2n (word_lsr (n2w ((2 : Nat) * tag)) 1 : word α) = tag := by replayed

/- HOL4: encode_header c (4 * tag) n = SOME hd ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 2 < dimindex (:α) ⇒
  tag < dimword (:α) ∧ (n2w hd && tag_mask c) ⋙ 4 = n2w tag -/
theorem encode_header_tag_mask_lsr4 {α : Type} [Nonempty α] (c : config) (tag : Nat) (n : Nat) (hd : Nat) :
    encode_header c ((4 : Nat) * tag) n = some hd ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            data_to_word.recordtype.config.seldef.len_size c + (2 : Nat) < dimindex α →
      tag < dimword α ∧ (word_lsr (word_and (n2w hd) (tag_mask c)) 4 : word α) = n2w tag := by replayed

/- HOL4: good_dimindex (:α) ∧ tag < dimword (:α) ⇒ (¬(n2w tag <₊ 10w) ∧ n2w tag && 1w = 0w ⇔ is_exn_tag tag) -/
theorem word_is_exn_tag {α : Type} [Nonempty α] (tag : Nat) :
    good_dimindex α ∧ tag < dimword α →
      (¬word_lo (n2w tag : word α) (n2w 10) ∧ (word_and (n2w tag) (n2w 1) : word α) = n2w 0) = is_exn_tag tag := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Block stamp tag block_fields,Word w)::vars) ∧ good_dimindex (:α) ∧ ¬(block_fields = [] ∧ ¬is_exn_tag tag) ⇒
  ∃addr hd.
    word_bit 0 w ∧ word_header c st w dm m = SOME (addr,n2w hd) ∧ ¬word_bit 2 (n2w hd) ∧ ¬word_bit 3 (n2w hd) ∧
    decode_length c (n2w hd) = n2w (LENGTH block_fields) ∧ LENGTH block_fields < dimword (:α) ∧ encode_header c (4 * tag) (LENGTH block_fields) = SOME hd ∧
    (word_is_clos c (n2w hd) ⇔ isClos tag block_fields) -/
theorem memory_rel_Block_header {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (stamp : Nat) (tag : Nat) (block_fields : List v) (w : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Block stamp tag block_fields, Word w) :: vars) ∧
        good_dimindex α ∧ ¬(block_fields = [] ∧ ¬is_exn_tag tag) →
      ∃ addr hd,
        word_bit 0 w ∧
          word_header c st w dm m = some (addr, n2w hd) ∧
            ¬word_bit 2 (n2w hd : word α) ∧
              ¬word_bit 3 (n2w hd : word α) ∧
                (decode_length c (n2w hd) : word α) = n2w (LENGTH block_fields) ∧
                  LENGTH block_fields < dimword α ∧
                    encode_header c ((4 : Nat) * tag) (LENGTH block_fields) = some hd ∧
                      word_is_clos c (n2w hd : word α) = isClos tag block_fields := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,w1)::vars) ∧ (do_cmp refs v1 v2 = Cmp_val result ∨ do_cmp refs v2 v1 = Cmp_val result) ⇒ ∃w. w1 = Word w -/
theorem memory_rel_do_cmp_Word {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (w1 : word_loc α) (vars : List (v × word_loc α)) (v2 : v) (result : Int) :
    memory_rel c be ts refs sp st m dm ((v1, w1) :: vars) ∧
        (do_cmp refs v1 v2 = Cmp_val result ∨ do_cmp refs v2 v1 = Cmp_val result) →
      ∃ w, w1 = Word w := by replayed

/- HOL4: good_dimindex (:α) ⇒ (word_cmp_res i j = 1w ⇔ i = j) -/
theorem word_cmp_res_eq_one {α : Type} [Nonempty α] (i : Int) (j : Int) :
    good_dimindex α → ((word_cmp_res i j : word α) = n2w 1) = (i = j) := by
  hol4 ⟨⟩ (rw_ [word_cmp_res_def]
  \\ gvs [misc.good_dimindex_def, dimword_def])

/- HOL4: dimindex (:α) = 32 ⇒
  ∀left right.
    (if (63 >< 32) left = (63 >< 32) right then word_cmp_res (&w2n ((31 >< 0) left)) (&w2n ((31 >< 0) right))
     else word_cmp_res (&w2n ((63 >< 32) left)) (&w2n ((63 >< 32) right))) = word_cmp_res (&w2n left) (&w2n right) -/
theorem word_cmp_res_word64_32 {α : Type} [Nonempty α] :
    dimindex α = 32 →
      ∀ (left right : word (Fin 64)),
        (if (word_extract 63 32 left : word α) = word_extract 63 32 right then
              word_cmp_res (int_of_num (w2n (word_extract 31 0 left : word α)))
                (int_of_num (w2n (word_extract 31 0 right : word α)))
            else
              word_cmp_res (int_of_num (w2n (word_extract 63 32 left : word α)))
                (int_of_num (w2n (word_extract 63 32 right : word α))) :
            word α) =
          word_cmp_res (int_of_num (w2n left)) (int_of_num (w2n right)) := by replayed

/- HOL4: (∀refs v1 v2 l ck b w1 w2 n.
     memory_rel c be ts refs sp st m dm ((v1,Word w1)::(v2,Word w2)::vars) ∧ vb_cmp_size refs v1 v2 = SOME (n,b) ∧
     ck = MIN (vs_depth v1) (vs_depth v2) ∧ n * dimword (:α) < l ∧ good_dimindex (:α) ⇒
     ∃res l1 ck1. word_eq c st dm m l ck w1 w2 = SOME (res,l1,ck1) ∧ res = word_cmp_res b 0 ∧ l ≤ l1 + n * dimword (:α)) ∧
  ∀refs v1 v2 l ck b w1 w2 t1 t2 n.
    memory_rel c be ts refs sp st m dm (eq_explode w1 m dm v1 ++ eq_explode w2 m dm v2 ++ vars) ∧
    LENGTH v2 = LENGTH v1 ∧ LENGTH v1 < dimword (:α) ∧ eq_assum w1 m dm v1 ∧ eq_assum w2 m dm v2 ∧
    vb_cmp_size_list refs v1 v2 = SOME (n,b) ∧ ck = MIN (vs_depth_list v1) (vs_depth_list v2) ∧ n * dimword (:α) < l ∧
    good_dimindex (:α) ⇒
    ∃res l1 ck1.
      word_eq_list c st dm m l ck (n2w (LENGTH v1)) w1 w2 = SOME (res,l1,ck1) ∧ res = word_cmp_res b 0 ∧
      l ≤ l1 + n * dimword (:α) -/
theorem word_eq_thm0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (be : Prop) (ts : Nat) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    (∀ (refs : spt (ref v)) (v1 v2 : v) (l ck : Nat) (b : Int) (w1 w2 : word α) (n : Nat),
        memory_rel c be ts refs sp st m dm ((v1, Word w1) :: (v2, Word w2) :: vars) ∧
            vb_cmp_size refs v1 v2 = some (n, b) ∧
              ck = MIN (vs_depth v1) (vs_depth v2) ∧ n * dimword α < l ∧ good_dimindex α →
          ∃ res l1 ck1,
            word_eq c st dm m l ck w1 w2 = some (res, l1, ck1) ∧
              res = word_cmp_res b (int_of_num 0) ∧ l ≤ l1 + n * dimword α) ∧
      ∀ (refs : spt (ref v)) (v1 v2 : List v) (l ck : Nat) (b : Int) (w1 w2 : word α) (t1 : β) (t2 : γ) (n : Nat),
        memory_rel c be ts refs sp st m dm (APPEND (APPEND (eq_explode w1 m dm v1) (eq_explode w2 m dm v2)) vars) ∧
            LENGTH v2 = LENGTH v1 ∧
              LENGTH v1 < dimword α ∧
                eq_assum w1 m dm v1 ∧
                  eq_assum w2 m dm v2 ∧
                    vb_cmp_size_list refs v1 v2 = some (n, b) ∧
                      ck = MIN (vs_depth_list v1) (vs_depth_list v2) ∧ n * dimword α < l ∧ good_dimindex α →
          ∃ res l1 ck1,
            word_eq_list c st dm m l ck (n2w (LENGTH v1)) w1 w2 = some (res, l1, ck1) ∧
              res = word_cmp_res b (int_of_num 0) ∧ l ≤ l1 + n * dimword α := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,Word w1)::(v2,Word w2)::vars) ∧ do_cmp refs v1 v2 = Cmp_val b ∧
  good_dimindex (:α) ⇒
  ∃res l1 ck1.
    word_eq c st dm m (MustTerminate_limit (:α) − 1) (MIN (vs_depth v1) (vs_depth v2)) w1 w2 = SOME (res,l1,ck1) ∧
    res = word_cmp_res b 0 -/
theorem word_eq_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (w1 : word α) (v2 : v) (w2 : word α) (vars : List (v × word_loc α)) (b : Int) :
    memory_rel c be ts refs sp st m dm ((v1, Word w1) :: (v2, Word w2) :: vars) ∧
        do_cmp refs v1 v2 = Cmp_val b ∧ good_dimindex α →
      ∃ res l1 ck1,
        word_eq c st dm m (MustTerminate_limit α - 1) (MIN (vs_depth v1) (vs_depth v2)) w1 w2 = some (res, l1, ck1) ∧
          res = word_cmp_res b (int_of_num 0) := by
  hol4 ⟨⟩ (rw_ []
  \\ drule do_cmp_IMP_vb_cmp_size
  \\ strip_tac
  \\ imp_res_tac memory_rel_limit
  \\ drule word_eq_thm0
  \\ fs []
  \\ disch_then (qspecl_then [MustTerminate_limit (α) - 1] mp_tac)
  \\ impl_tac
  >- gvs [dimword_def, misc.good_dimindex_def]
  \\ strip_tac
  \\ rw_ [])

/- HOL4: (∀v. vs_depth v ≤ v_depth v) ∧ ∀vs. vs_depth_list vs ≤ (if NULL vs then 0 else 1) + MAX_LIST (MAP v_depth vs) -/
theorem vs_depth_le_v_depth :
    (∀ (v : v), vs_depth v ≤ v_depth v) ∧
      ∀ (vs : List v), vs_depth_list vs ≤ (if NULL vs then 0 else 1) + MAX_LIST (MAP v_depth vs) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,w1)::vars) ∧ good_dimindex (:α) ⇒ v_depth v1 ≤ dimword (:α) -/
theorem memory_rel_v_depth_limit {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (w1 : word_loc α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v1, w1) :: vars) ∧ good_dimindex α → v_depth v1 ≤ dimword α := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v1,Word w1)::(v2,Word w2)::vars) ∧ do_cmp refs v1 v2 = Cmp_val b ∧
  good_dimindex (:α) ⇒
  (word_ptr_eq c m dm st w1 w2 ⇔ b = 0) -/
theorem word_ptr_eq_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v1 : v) (w1 : word α) (v2 : v) (w2 : word α) (vars : List (v × word_loc α)) (b : Int) :
    memory_rel c be ts refs sp st m dm ((v1, Word w1) :: (v2, Word w2) :: vars) ∧
        do_cmp refs v1 v2 = Cmp_val b ∧ good_dimindex α →
      word_ptr_eq c m dm st w1 w2 = (b = int_of_num 0) := by
  hol4 ⟨⟩ (rw_ []
  \\ drule_all word_eq_thm
  \\ disch_then (choose res (choose l1 (choose ck1 assume_tac)))
  \\ hol_have (v_depth v1 ≤ dimword (α)) by_ (drule_all memory_rel_v_depth_limit
   \\ simp_ [])
  \\ hol_have (vs_depth v1 ≤ dimword (α)) by_ (irule LESS_EQ_TRANS
   \\ qexists_tac (v_depth v1)
   \\ simp_ [vs_depth_le_v_depth])
  \\ hol_have (MIN (vs_depth v1) (vs_depth v2) ≤ MustTerminate_limit (α)) by_ (rw_ [MIN_DEF, MustTerminate_limit_def]
   \\ decide_tac)
  \\ drule word_eq_add_clock
  \\ disch_then (qspecl_then [MustTerminate_limit (α) - MIN (vs_depth v1) (vs_depth v2)] assume_tac)
  \\ hol_have (word_eq c st dm m (MustTerminate_limit (α) - 1) (MustTerminate_limit (α)) w1 w2 = some (res,l1,ck1 + (MustTerminate_limit (α) - MIN (vs_depth v1) (vs_depth v2)))) by_ (hol_have (MIN (vs_depth v1) (vs_depth v2) + (MustTerminate_limit (α) - MIN (vs_depth v1) (vs_depth v2)) = MustTerminate_limit (α)) by_ simp_ []
   \\ fs [])
  \\ hol_have (w1 = w2 → b = 0) by_ (strip_tac
   \\ gvs []
   \\ drule_all memory_rel_ptr_eq
   \\ simp_ [])
  \\ simp_ [word_ptr_eq_def, word_cmp_res_eq_one]
  \\ metis_tac [])

/- HOL4: ∀xs ys a ff. (word_list a (MAP Word xs) * ff) (fun2set (m,dm)) ∧ LENGTH xs = LENGTH ys ⇒ word_mem_eq a ys dm m = SOME (xs = ys) -/
theorem word_mem_eq_thm {β α : Type} [Nonempty β] [Nonempty α] (m : word β → word_loc α) (dm : word β → Prop) (xs : List (word α)) (ys : List (word α)) (a : word β) (ff : (word β × word_loc α → Prop) → Prop) :
    STAR (word_list a (MAP Word xs)) ff (fun2set (m, dm)) ∧ LENGTH xs = LENGTH ys → word_mem_eq a ys dm m = some (xs = ys) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,Word w)::vars) ∧ good_dimindex (:α) ⇒
  if small_int (dimindex (:α)) j then Smallnum j = w ⇔ i = j
  else
    case bignum_words c j of
      NONE => i ≠ j
    | SOME words =>
      if ¬word_bit 0 w then i ≠ j else ∃a. get_real_addr c st w = SOME a ∧ word_mem_eq a words dm m = SOME (i = j) -/
theorem memory_rel_Number_const_test {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (w : word α) (vars : List (v × word_loc α)) (j : Int) :
    memory_rel c be ts refs sp st m dm ((v.Number i, Word w) :: vars) ∧ good_dimindex α →
      if small_int (dimindex α) j then (Smallnum j = w) = (i = j)
      else
        match bignum_words c j with
        | none => ¬i = j
        | some words =>
          if ¬word_bit 0 w then ¬i = j else ∃ a, get_real_addr c st w = some a ∧ word_mem_eq a words dm m = some (i = j) := by replayed_by_kernel

/- HOL4: memory_rel c be ts refs sp st m dm ((Word64 i,v)::vars) ∧ good_dimindex (:α) ⇒
  ∃w a words h.
    v = Word w ∧ get_real_addr c st w = SOME a ∧ word_mem_eq (a + bytes_in_word) words dm m = SOME (i = j) ∧
    encode_header c word64_tag (LENGTH words) = SOME h ∧
    if dimindex (:α) < 64 then words = [(63 >< 32) j; (31 >< 0) j] else words = [(63 >< 0) j] -/
theorem memory_rel_Word64_const_test {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : word (Fin 64)) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (j : word (Fin 64)) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.Word64 i, v) :: vars) ∧ good_dimindex α →
      ∃ w a words h,
        v = Word w ∧
          get_real_addr c st w = some a ∧
            word_mem_eq (word_add a bytes_in_word) words dm m = some (i = j) ∧
              encode_header c word64_tag (LENGTH words) = some h ∧
                if dimindex α < 64 then words = [word_extract 63 32 j, word_extract 31 0 j]
                else words = [word_extract 63 0 j] := by replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧
  m + 2 ** shift (dimindex (:α)) < 2 ** (c.len_size + shift (dimindex (:α))) ∧ n + 2 ** shift (dimindex (:α)) < 2 ** (c.len_size + shift (dimindex (:α))) ⇒
  (n2w (make_byte_header c T m) = n2w (make_byte_header c T n) ⇔ m = n) -/
theorem byte_header_word_eq {α : Type} [Nonempty α] (c : config) (m : Nat) (n : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α ∧
            m + (2 : Nat) ^ word_shift (dimindex α) <
                (2 : Nat) ^ (data_to_word.recordtype.config.seldef.len_size c + word_shift (dimindex α)) ∧
              n + (2 : Nat) ^ word_shift (dimindex α) <
                (2 : Nat) ^ (data_to_word.recordtype.config.seldef.len_size c + word_shift (dimindex α)) →
      ((n2w (make_byte_header c True m) : word α) = n2w (make_byte_header c True n)) = (m = n) := by replayed

/- HOL4: byte_len (dimindex (:α)) m < 2 ** c.len_size ∧ byte_len (dimindex (:α)) m < 2 ** (dimindex (:α) − 4) ∧ byte_len (dimindex (:α)) n < 2 ** c.len_size ∧
  byte_len (dimindex (:α)) n < 2 ** (dimindex (:α) − 4) ∧ good_dimindex (:α) ∧ 2 < dimindex (:α) − (if dimindex (:α) = 32 then 2 else 3) − c.len_size ∧
  arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ⇒
  (n2w (make_byte_header c T m) = n2w (make_byte_header c T n) ⇔ m = n) -/
theorem make_byte_header_word_eq {α : Type} [Nonempty α] (m : Nat) (c : config) (n : Nat) :
    byte_len (dimindex α) m < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c ∧
        byte_len (dimindex α) m < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
          byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c ∧
            byte_len (dimindex α) n < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
              good_dimindex α ∧
                2 <
                    dimindex α - (if dimindex α = 32 then 2 else 3 : Nat) -
                      data_to_word.recordtype.config.seldef.len_size c ∧
                  arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                    data_to_word.recordtype.config.seldef.len_size c + (9 : Nat) < dimindex α →
      ((n2w (make_byte_header c True m) : word α) = n2w (make_byte_header c True n)) = (m = n) := by
  hol4 ⟨⟩ (strip_tac
  \\ irule byte_header_word_eq
  \\ fs [misc.good_dimindex_def, backend_common.word_shift_def, byte_len_def]
  \\ fs [ADD_DIV_EQ, DIV_LT_X, EXP_ADD]
  \\ decide_tac)

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ i2w (w2i w) = w2w w -/
theorem i2w_w2i_same_width {β α : Type} [Nonempty β] [Nonempty α] (w : word β) :
    dimindex α = dimindex β → (i2w (w2i w) : word α) = w2w w := by replayed

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ w2w (set_byte a b w be) = set_byte (w2w a) b (w2w w) be -/
theorem w2w_set_byte_same_width {β α : Type} [Nonempty β] [Nonempty α] (a : word β) (b : word (Fin 8)) (w : word β) (be : Prop) :
    dimindex α = dimindex β → (w2w (set_byte a b w be) : word α) = set_byte (w2w a) b (w2w w) be := by replayed

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ w2w (bytes_to_word k a bs w be) = bytes_to_word k (w2w a) bs (w2w w) be -/
theorem w2w_bytes_to_word_same_width {β α : Type} [Nonempty β] [Nonempty α] (k : Nat) (a : word β) (bs : List (word (Fin 8))) (w : word β) (be : Prop) :
    dimindex α = dimindex β → (w2w (bytes_to_word k a bs w be) : word α) = bytes_to_word k (w2w a) bs (w2w w) be := by replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒
  MAP i2w (write_bytes c bs (REPLICATE n 0)) = write_bytes bs (REPLICATE n 0w) c.be -/
theorem write_bytes_zeros {α : Type} [Nonempty α] (c : config) (bs : List (word (Fin 8))) (n : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (MAP i2w (data_to_word.write_bytes c bs (REPLICATE n (int_of_num 0))) : List (word α)) =
        write_bytes bs (REPLICATE n (n2w 0)) (data_to_word.recordtype.config.seldef.be c) := by
  hol4 ⟨⟩ (revert_var bs
  \\ Induct_on n
  \\ simp_ [data_to_word.write_bytes_def, write_bytes_def, REPLICATE]
  \\ rw_ []
  \\ Cases_on (c.arch_width)
  \\ gvs [asm.arch_width_bits_def, asm.arch_bytes_def]
  \\ simp_ [data_to_word.write_bytes_def, write_bytes_def, REPLICATE, i2w_w2i_same_width, w2w_bytes_to_word_same_width, w2w_0, integer_word.i2w_0]
  \\ qpat_x_assum (_ = dimindex (α)) (gsym assume_tac)
  \\ fs [])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl i,v)::vars) ∧ lookup i refs = SOME (ByteArray T other) ∧
  good_dimindex (:α) ⇒
  (let
     t = implode (MAP (CHR ∘ w2n) other)
   in
     (part_to_words c LN (Str s) 0 = NONE ⇒ s ≠ t) ∧
     ∀x res.
       part_to_words c LN (Str s) 0 = SOME (x,res) ⇒
       ∃w a. v = Word w ∧ get_real_addr c st w = SOME a ∧ word_mem_eq a (MAP (i2w ∘ SND) res) dm m = SOME (s = t)) -/
theorem memory_rel_String_const_test {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (i : Nat) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (other : List (word (Fin 8))) (s : mlstring) :
    memory_rel c be ts refs sp st m dm ((dataSem.v.RefPtr bl i, v) :: vars) ∧
        lookup i refs = some (bvlSem.ByteArray True other) ∧ good_dimindex α →
      let t := implode (MAP (CHR ∘ w2n) other);
      (part_to_words c LN (Str s) (int_of_num 0) = none → ¬s = t) ∧
        ∀ (x : Prop × Int) (res : List (Prop × Int)),
          part_to_words c LN (Str s) (int_of_num 0) = some (x, res) →
            ∃ w a,
              v = Word w ∧ get_real_addr c st w = some a ∧ word_mem_eq a (MAP (i2w ∘ Prod.snd) res) dm m = some (s = t) := by replayed

/- HOL4: 1w && w = 0w ⇔ ¬word_bit 0 w -/
theorem word_1_and_eq_0 {α : Type} [Nonempty α] (w : word α) : (word_and (n2w 1) w = n2w 0) = ¬word_bit 0 w := by
  hol4 ⟨⟩ (fs [word_bit_test])

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word w1)::(Number i2,Word w2)::vars) ∧ good_dimindex (:α) ⇒
  (let
     (lw,hw) = single_mul w1 w2 0w
   in
     hw ‖ (w1 ‖ w2) && 1w = 0w ⇒ memory_rel c be ts refs sp st m dm ((Number (i1 * i2),Word (lw ⋙ 1))::vars)) -/
theorem memory_rel_Number_single_mul {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word α) (i2 : Int) (w2 : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word w1) :: (v.Number i2, Word w2) :: vars) ∧ good_dimindex α →
      let (lw, hw) := single_mul w1 w2 (n2w 0);
      word_or hw (word_and (word_or w1 w2) (n2w 1)) = n2w 0 →
        memory_rel c be ts refs sp st m dm ((v.Number (i1 * i2), Word (word_lsr lw 1)) :: vars) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word w1)::vars) ∧ small_int (dimindex (:α)) (&n) ∧ good_dimindex (:α) ⇒
  (w1 ⇄ 1 <₊ n2w n ⇔ 0 ≤ i1 ∧ i1 < &n) ∧ (w1 ⇄ 1 ≤₊ n2w n ⇔ 0 ≤ i1 ∧ i1 ≤ &n) -/
theorem memory_rel_bounds_check {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (w1 : word α) (vars : List (v × word_loc α)) (n : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word w1) :: vars) ∧
        small_int (dimindex α) (int_of_num n) ∧ good_dimindex α →
      word_lo (word_ror w1 1) (n2w n) = (int_of_num 0 ≤ i1 ∧ i1 < int_of_num n) ∧
        word_ls (word_ror w1 1) (n2w n) = (int_of_num 0 ≤ i1 ∧ i1 ≤ int_of_num n) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,Word w)::vars) ∧ lookup p refs = SOME (ByteArray fl vals) ∧
  good_dimindex (:α) ∧ get_real_addr c st w = SOME a ∧ i < LENGTH vals ⇒
  ∃m1.
    mem_store_byte_aux m dm be (a + bytes_in_word + n2w i) b = SOME m1 ∧
    memory_rel c be ts (insert p (ByteArray fl vals❲i ↦ b❳) refs) sp st m1 dm ((RefPtr bl p,Word w)::vars) -/
theorem memory_rel_ByteArray_IMP_store {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (w : word α) (vars : List (v × word_loc α)) (fl : Prop) (vals : List (word (Fin 8))) (a : word α) (i : Nat) (b : word (Fin 8)) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p, Word w) :: vars) ∧
        lookup p refs = some (bvlSem.ByteArray fl vals) ∧
          good_dimindex α ∧ get_real_addr c st w = some a ∧ i < LENGTH vals →
      ∃ m1,
        mem_store_byte_aux m dm be (word_add (word_add a bytes_in_word) (n2w i)) b = some m1 ∧
          memory_rel c be ts (sptree.insert p (bvlSem.ByteArray fl (LUPDATE b i vals)) refs) sp st m1 dm
            ((v.RefPtr bl p, Word w) :: vars) := by replayed

/- HOL4: ∀n xp yp ys ys1 m.
    memory_rel c be ts (insert p2 (ByteArray fl_ys ys) refs) sp st m dm ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
    lookup p1 refs = SOME (ByteArray fl_xs xs) ∧ list_copy_fwd n xp xs yp ys = SOME ys1 ∧ good_dimindex (:α) ∧
    n < dimword (:α) ∧ p1 ≠ p2 ⇒
    ∃w1 w2 a1 a2 m1.
      v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_fwd be (n2w n) (a1 + bytes_in_word + n2w xp) (a2 + bytes_in_word + n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm
        ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) -/
theorem word_copy_fwd_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (p2 : Nat) (fl_ys : Prop) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl1 : Prop) (p1 : Nat) (v1 : word_loc α) (bl2 : Prop) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl_xs : Prop) (xs : List (word (Fin 8))) (n : Nat) (xp : Nat) (yp : Nat) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys) refs) sp st m dm
          ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray fl_xs xs) ∧
          list_copy_fwd n xp xs yp ys = some ys1 ∧ good_dimindex α ∧ n < dimword α ∧ ¬p1 = p2 →
      ∃ w1 w2 a1 a2 m1,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            get_real_addr c st w1 = some a1 ∧
              get_real_addr c st w2 = some a2 ∧
                word_copy_fwd be (n2w n) (word_add (word_add a1 bytes_in_word) (n2w xp))
                      (word_add (word_add a2 bytes_in_word) (n2w yp)) m dm =
                    some m1 ∧
                  memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                    ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) := by replayed

/- HOL4: ∀n xp yp ys ys1 m.
    memory_rel c be ts (insert p2 (ByteArray fl_ys ys) refs) sp st m dm ((RefPtr bl p2,v2)::vars) ∧
    list_copy_fwd_alias n xp yp ys = SOME ys1 ∧ good_dimindex (:α) ∧ n < dimword (:α) ⇒
    ∃w2 a2 m1.
      v2 = Word w2 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_fwd be (n2w n) (a2 + bytes_in_word + n2w xp) (a2 + bytes_in_word + n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm ((RefPtr bl p2,v2)::vars) -/
theorem word_copy_fwd_alias_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (p2 : Nat) (fl_ys : Prop) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl : Prop) (v2 : word_loc α) (vars : List (v × word_loc α)) (n : Nat) (xp : Nat) (yp : Nat) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys) refs) sp st m dm ((v.RefPtr bl p2, v2) :: vars) ∧
        list_copy_fwd_alias n xp yp ys = some ys1 ∧ good_dimindex α ∧ n < dimword α →
      ∃ w2 a2 m1,
        v2 = Word w2 ∧
          get_real_addr c st w2 = some a2 ∧
            word_copy_fwd be (n2w n) (word_add (word_add a2 bytes_in_word) (n2w xp))
                  (word_add (word_add a2 bytes_in_word) (n2w yp)) m dm =
                some m1 ∧
              memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                ((v.RefPtr bl p2, v2) :: vars) := by replayed

/- HOL4: ∀n xp yp ys ys1 m.
    memory_rel c be ts (insert p2 (ByteArray fl_ys ys) refs) sp st m dm ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
    lookup p1 refs = SOME (ByteArray fl_xs xs) ∧ list_copy_bwd n xp xs yp ys = SOME ys1 ∧ good_dimindex (:α) ∧
    n < dimword (:α) ∧ p1 ≠ p2 ⇒
    ∃w1 w2 a1 a2 m1.
      v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_bwd be (n2w n) (a1 + bytes_in_word + n2w xp) (a2 + bytes_in_word + n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm
        ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) -/
theorem word_copy_bwd_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (p2 : Nat) (fl_ys : Prop) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl1 : Prop) (p1 : Nat) (v1 : word_loc α) (bl2 : Prop) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl_xs : Prop) (xs : List (word (Fin 8))) (n : Nat) (xp : Nat) (yp : Nat) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys) refs) sp st m dm
          ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray fl_xs xs) ∧
          list_copy_bwd n xp xs yp ys = some ys1 ∧ good_dimindex α ∧ n < dimword α ∧ ¬p1 = p2 →
      ∃ w1 w2 a1 a2 m1,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            get_real_addr c st w1 = some a1 ∧
              get_real_addr c st w2 = some a2 ∧
                word_copy_bwd be (n2w n) (word_add (word_add a1 bytes_in_word) (n2w xp))
                      (word_add (word_add a2 bytes_in_word) (n2w yp)) m dm =
                    some m1 ∧
                  memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                    ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) := by replayed

/- HOL4: ∀n xp yp ys ys1 m.
    memory_rel c be ts (insert p2 (ByteArray fl_ys ys) refs) sp st m dm ((RefPtr bl p2,v2)::vars) ∧
    list_copy_bwd_alias n xp yp ys = SOME ys1 ∧ good_dimindex (:α) ∧ n < dimword (:α) ⇒
    ∃w2 a2 m1.
      v2 = Word w2 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_bwd be (n2w n) (a2 + bytes_in_word + n2w xp) (a2 + bytes_in_word + n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm ((RefPtr bl p2,v2)::vars) -/
theorem word_copy_bwd_alias_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (p2 : Nat) (fl_ys : Prop) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl : Prop) (v2 : word_loc α) (vars : List (v × word_loc α)) (n : Nat) (xp : Nat) (yp : Nat) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys) refs) sp st m dm ((v.RefPtr bl p2, v2) :: vars) ∧
        list_copy_bwd_alias n xp yp ys = some ys1 ∧ good_dimindex α ∧ n < dimword α →
      ∃ w2 a2 m1,
        v2 = Word w2 ∧
          get_real_addr c st w2 = some a2 ∧
            word_copy_bwd be (n2w n) (word_add (word_add a2 bytes_in_word) (n2w xp))
                  (word_add (word_add a2 bytes_in_word) (n2w yp)) m dm =
                some m1 ∧
              memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                ((v.RefPtr bl p2, v2) :: vars) := by replayed

/- HOL4: ∀n xp xs yp ys. xp + n ≤ LENGTH xs ∧ yp + n ≤ LENGTH ys ⇒ list_copy_fwd n xp xs yp ys = SOME (TAKE yp ys ++ TAKE n (DROP xp xs) ++ DROP (n + yp) ys) -/
theorem list_copy_fwd_eq {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (xs : List α) (yp : Nat) (ys : List α) :
    xp + n ≤ LENGTH xs ∧ yp + n ≤ LENGTH ys →
      list_copy_fwd n xp xs yp ys = some (APPEND (APPEND (TAKE yp ys) (TAKE n (DROP xp xs))) (DROP (n + yp) ys)) := by replayed

/- HOL4: ∀n xp xs yp ys.
    n ≤ xp + 1 ∧ xp < LENGTH xs ∧ n ≤ yp + 1 ∧ yp < LENGTH ys ⇒
    list_copy_bwd n xp xs yp ys = SOME (TAKE (yp + 1 − n) ys ++ TAKE n (DROP (xp + 1 − n) xs) ++ DROP (yp + 1) ys) -/
theorem list_copy_bwd_eq {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (xs : List α) (yp : Nat) (ys : List α) :
    n ≤ xp + 1 ∧ xp < LENGTH xs ∧ n ≤ yp + 1 ∧ yp < LENGTH ys →
      list_copy_bwd n xp xs yp ys =
        some (APPEND (APPEND (TAKE (yp + 1 - n) ys) (TAKE n (DROP (xp + 1 - n) xs))) (DROP (yp + 1) ys)) := by replayed

/- HOL4: ∀xs ys xp yp n ys1. copy_array (xs,&xp) (&n) (SOME (ys,&yp)) = SOME ys1 ⇒ list_copy n xp xs yp ys = SOME ys1 -/
theorem list_copy_thm {α : Type} [Nonempty α] (xs : List α) (ys : List α) (xp : Nat) (yp : Nat) (n : Nat) (ys1 : List α) :
    copy_array (xs, int_of_num xp) (int_of_num n) (some (ys, int_of_num yp)) = some ys1 →
      list_copy n xp xs yp ys = some ys1 := by replayed

/- HOL4: ∀n xp yp ys. yp ≤ xp ∧ xp + n ≤ LENGTH ys ∧ yp + n ≤ LENGTH ys ⇒ list_copy_fwd_alias n xp yp ys = SOME (TAKE yp ys ++ TAKE n (DROP xp ys) ++ DROP (n + yp) ys) -/
theorem list_copy_fwd_alias_eq {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (yp : Nat) (ys : List α) :
    yp ≤ xp ∧ xp + n ≤ LENGTH ys ∧ yp + n ≤ LENGTH ys →
      list_copy_fwd_alias n xp yp ys = some (APPEND (APPEND (TAKE yp ys) (TAKE n (DROP xp ys))) (DROP (n + yp) ys)) := by replayed

/- HOL4: ∀n xp yp ys.
    xp ≤ yp ∧ n ≤ xp + 1 ∧ xp < LENGTH ys ∧ n ≤ yp + 1 ∧ yp < LENGTH ys ⇒
    list_copy_bwd_alias n xp yp ys = SOME (TAKE (yp + 1 − n) ys ++ TAKE n (DROP (xp + 1 − n) ys) ++ DROP (yp + 1) ys) -/
theorem list_copy_bwd_alias_eq {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (yp : Nat) (ys : List α) :
    xp ≤ yp ∧ n ≤ xp + 1 ∧ xp < LENGTH ys ∧ n ≤ yp + 1 ∧ yp < LENGTH ys →
      list_copy_bwd_alias n xp yp ys =
        some (APPEND (APPEND (TAKE (yp + 1 - n) ys) (TAKE n (DROP (xp + 1 - n) ys))) (DROP (yp + 1) ys)) := by replayed

/- HOL4: ∀ys xp yp n ys1. copy_array (ys,&xp) (&n) (SOME (ys,&yp)) = SOME ys1 ⇒ list_copy_alias n xp yp ys = SOME ys1 -/
theorem list_copy_alias_thm {α : Type} [Nonempty α] (ys : List α) (xp : Nat) (yp : Nat) (n : Nat) (ys1 : List α) :
    copy_array (ys, int_of_num xp) (int_of_num n) (some (ys, int_of_num yp)) = some ys1 →
      list_copy_alias n xp yp ys = some ys1 := by replayed

/- HOL4: ∀xs ys xp n. copy_array (xs,&xp) (&n) NONE = SOME ys ⇒ list_copy_fwd n xp xs 0 (REPLICATE n 0w) = SOME ys -/
theorem copy_array_NONE_IMP {α : Type} [Nonempty α] (xs : List (word α)) (ys : List (word α)) (xp : Nat) (n : Nat) :
    copy_array (xs, int_of_num xp) (int_of_num n) none = some ys → list_copy_fwd n xp xs 0 (REPLICATE n (n2w 0)) = some ys := by replayed

/- HOL4: good_dimindex (:α) ⇒ word_copy_bwd be 0w a1 a2 m dm = SOME m -/
theorem word_copy_bwd_0 {α : Type} [Nonempty α] (be : Prop) (a1 : word α) (a2 : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    good_dimindex α → word_copy_bwd be (n2w 0) a1 a2 m dm = some m := by
  hol4 ⟨⟩ (rw_ [misc.good_dimindex_def]
  \\ once_rewrite_tac [word_copy_bwd_def]
  \\ fs [dimword_def, WORD_LO])

/- HOL4: ∀n xp yp xs ys ys1 m.
    memory_rel c be ts refs sp st m dm ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
    lookup p1 refs = SOME (ByteArray fl_xs xs) ∧ lookup p2 refs = SOME (ByteArray fl_ys ys) ∧
    copy_array (xs,&xp) (&n) (SOME (ys,&yp)) = SOME ys1 ∧ good_dimindex (:α) ∧ p1 ≠ p2 ⇒
    ∃w1 w2 a1 a2 m1.
      v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_array be (n2w n) (a1 + bytes_in_word) (n2w xp) (a2 + bytes_in_word) (n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm
        ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) -/
theorem word_copy_array_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl1 : Prop) (p1 : Nat) (v1 : word_loc α) (bl2 : Prop) (p2 : Nat) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl_xs : Prop) (fl_ys : Prop) (n : Nat) (xp : Nat) (yp : Nat) (xs : List (word (Fin 8))) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray fl_xs xs) ∧
          lookup p2 refs = some (bvlSem.ByteArray fl_ys ys) ∧
            copy_array (xs, int_of_num xp) (int_of_num n) (some (ys, int_of_num yp)) = some ys1 ∧
              good_dimindex α ∧ ¬p1 = p2 →
      ∃ w1 w2 a1 a2 m1,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            get_real_addr c st w1 = some a1 ∧
              get_real_addr c st w2 = some a2 ∧
                word_copy_array be (n2w n) (word_add a1 bytes_in_word) (n2w xp) (word_add a2 bytes_in_word) (n2w yp) m
                      dm =
                    some m1 ∧
                  memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                    ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) := by replayed

/- HOL4: ∀n xp yp ys ys1 m.
    memory_rel c be ts refs sp st m dm ((RefPtr bl p2,v2)::vars) ∧ lookup p2 refs = SOME (ByteArray fl_ys ys) ∧
    copy_array (ys,&xp) (&n) (SOME (ys,&yp)) = SOME ys1 ∧ good_dimindex (:α) ⇒
    ∃w2 a2 m1.
      v2 = Word w2 ∧ get_real_addr c st w2 = SOME a2 ∧
      word_copy_array be (n2w n) (a2 + bytes_in_word) (n2w xp) (a2 + bytes_in_word) (n2w yp) m dm = SOME m1 ∧
      memory_rel c be ts (insert p2 (ByteArray fl_ys ys1) refs) sp st m1 dm ((RefPtr bl p2,v2)::vars) -/
theorem word_copy_array_alias_thm {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (bl : Prop) (p2 : Nat) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl_ys : Prop) (n : Nat) (xp : Nat) (yp : Nat) (ys : List (word (Fin 8))) (ys1 : List (word (Fin 8))) (m : word α → word_loc α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p2, v2) :: vars) ∧
        lookup p2 refs = some (bvlSem.ByteArray fl_ys ys) ∧
          copy_array (ys, int_of_num xp) (int_of_num n) (some (ys, int_of_num yp)) = some ys1 ∧ good_dimindex α →
      ∃ w2 a2 m1,
        v2 = Word w2 ∧
          get_real_addr c st w2 = some a2 ∧
            word_copy_array be (n2w n) (word_add a2 bytes_in_word) (n2w xp) (word_add a2 bytes_in_word) (n2w yp) m dm =
                some m1 ∧
              memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl_ys ys1) refs) sp st m1 dm
                ((v.RefPtr bl p2, v2) :: vars) := by replayed

/- HOL4: word_of_byte 0w = 0w -/
theorem word_of_byte_0 {α : Type} [Nonempty α] : (word_of_byte (n2w 0) : word α) = n2w 0 := by
  hol4 ⟨⟩ (rw_ [word_of_byte_def])

/- HOL4: ∀nb a. last_bytes nb 0w a 0w be = 0w -/
theorem last_bytes_0 {α : Type} [Nonempty α] (be : Prop) (nb : Nat) (a : word α) :
    last_bytes nb (n2w 0) a (n2w 0) be = n2w 0 := by replayed

/- HOL4: ∀n a. (REPLICATE n x)❲a ↦ x❳ = REPLICATE n x -/
theorem LUPDATE_REPLICATE {α : Type} [Nonempty α] (x : α) (n : Nat) (a : Nat) :
    LUPDATE x a (REPLICATE n x) = REPLICATE n x := by
  hol4 ⟨n a⟩ (Induct
  \\ rewrite_tac [REPLICATE, LUPDATE_def]
  \\ Cases
  \\ simp_ [REPLICATE, LUPDATE_def])
attribute [hol_ss] LUPDATE_REPLICATE

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p1,v1)::vars) ∧ new ∉ domain refs ∧
  lookup p1 refs = SOME (ByteArray fl_xs xs) ∧ copy_array (xs,&xp) (&n) NONE = SOME ys ∧
  byte_len (dimindex (:α)) n < sp ∧ byte_len (dimindex (:α)) n < 2 ** (dimindex (:α) − 4) ∧
  byte_len (dimindex (:α)) n < 2 ** c.len_size ∧ good_dimindex (:α) ⇒
  ∃free curr a1 a2 m1 m2 w1 w2.
    v1 = Word w1 ∧ get_real_addr c st w1 = SOME a1 ∧
    make_ptr c (free − curr) 0w (byte_len (dimindex (:α)) n) = Word w2 ∧ get_real_addr c st w2 = SOME a2 ∧
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    store_list free (Word (n2w (make_byte_header c fl n))::REPLICATE (byte_len (dimindex (:α)) n) (Word 0w)) m dm =
    SOME m1 ∧ word_copy_fwd be (n2w n) (a1 + bytes_in_word + n2w xp) (a2 + bytes_in_word) m1 dm = SOME m2 ∧
    memory_rel c be ts (insert new (ByteArray fl ys) refs) (sp − (byte_len (dimindex (:α)) n + 1))
      st⟨NextFree ↦ Word (free + bytes_in_word * n2w (byte_len (dimindex (:α)) n + 1))⟩ m2 dm
      ((RefPtr T new,Word w2)::vars) -/
theorem memory_rel_copy_array_NONE {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p1 : Nat) (v1 : word_loc α) (vars : List (v × word_loc α)) (new : Nat) (fl_xs : Prop) (xs : List (word (Fin 8))) (xp : Nat) (n : Nat) (ys : List (word (Fin 8))) (fl : Prop) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p1, v1) :: vars) ∧
        ¬IN new (domain refs) ∧
          lookup p1 refs = some (bvlSem.ByteArray fl_xs xs) ∧
            copy_array (xs, int_of_num xp) (int_of_num n) none = some ys ∧
              byte_len (dimindex α) n < sp ∧
                byte_len (dimindex α) n < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
                  byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c ∧
                    good_dimindex α →
      ∃ free curr a1 a2 m1 m2 w1 w2,
        v1 = Word w1 ∧
          get_real_addr c st w1 = some a1 ∧
            make_ptr c (word_sub free curr) (n2w 0 : word β) (byte_len (dimindex α) n) = Word w2 ∧
              get_real_addr c st w2 = some a2 ∧
                FLOOKUP st NextFree = some (Word free) ∧
                  FLOOKUP st CurrHeap = some (Word curr) ∧
                    store_list free
                          (Word (n2w (make_byte_header c fl n)) :: REPLICATE (byte_len (dimindex α) n) (Word (n2w 0))) m
                          dm =
                        some m1 ∧
                      word_copy_fwd be (n2w n) (word_add (word_add a1 bytes_in_word) (n2w xp)) (word_add a2 bytes_in_word)
                            m1 dm =
                          some m2 ∧
                        memory_rel c be ts (sptree.insert new (bvlSem.ByteArray fl ys) refs)
                          (sp - (byte_len (dimindex α) n + (1 : Nat)))
                          (FUPDATE st
                            (NextFree,
                              Word (word_add free (word_mul bytes_in_word (n2w (byte_len (dimindex α) n + (1 : Nat)))))))
                          m2 dm ((v.RefPtr True new, Word w2) :: vars) := by replayed

/- HOL4: ∀ls a m x. isWord (m x) ⇒ isWord (write_bytearray a ls m dm be x) -/
theorem write_bytearray_isWord {α : Type} [Nonempty α] (dm : word α → Prop) (be : Prop) (ls : List (word (Fin 8))) (a : word α) (m : word α → word_loc α) (x : word α) :
    isWord (m x) → isWord (write_bytearray a ls m dm be x) := by
  hol4 ⟨ls a m x⟩ (Induct
  \\ rw_ [wordSem.write_bytearray_def]
  \\ rw_ [wordSem.mem_store_byte_aux_def]
  \\ every_case_tac
  \\ fs []
  \\ simp_ [APPLY_UPDATE_THM]
  \\ rw_ [isWord_def])

/- HOL4: ∀xs ys a m dm be.
    (∀i. i < LENGTH xs + LENGTH ys ⇒ ∃b. mem_load_byte_aux m dm be (a + n2w i) = SOME b) ⇒
    write_bytearray a (xs ++ ys) m dm be = write_bytearray a xs (write_bytearray (a + n2w (LENGTH xs)) ys m dm be) dm be -/
theorem write_bytearray_append {α : Type} [Nonempty α] (xs : List (word (Fin 8))) (ys : List (word (Fin 8))) (a : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) :
    (∀ (i : Nat), i < LENGTH xs + LENGTH ys → ∃ b, mem_load_byte_aux m dm be (word_add a (n2w i)) = some b) →
      write_bytearray a (APPEND xs ys) m dm be =
        write_bytearray a xs (write_bytearray (word_add a (n2w (LENGTH xs))) ys m dm be) dm be := by replayed

/- HOL4: ∀rest bytes bytes0 m refs.
    memory_rel c be stm refs sp st m dm ((RefPtr b n,Word w)::vs) ∧ lookup n refs = SOME (ByteArray F (bytes0 ++ rest)) ∧ LENGTH bytes = LENGTH bytes0 ∧
    get_real_simple_addr c st w = SOME a ∧ good_dimindex (:α) ⇒
    memory_rel c be stm (insert n (ByteArray F (bytes ++ rest)) refs) sp st (write_bytearray (a + bytes_in_word) bytes m dm be) dm ((RefPtr b n,Word w)::vs) -/
theorem memory_rel_write_bytearray_lemma {α : Type} [Nonempty α] (c : config) (be : Prop) (stm : Nat) (sp : Nat) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (b : Prop) (n : Nat) (w : word α) (vs : List (v × word_loc α)) (a : word α) (rest : List (word (Fin 8))) (bytes : List (word (Fin 8))) (bytes0 : List (word (Fin 8))) (m : word α → word_loc α) (refs : spt (ref v)) :
    memory_rel c be stm refs sp st m dm ((v.RefPtr b n, Word w) :: vs) ∧
        lookup n refs = some (bvlSem.ByteArray False (APPEND bytes0 rest)) ∧
          LENGTH bytes = LENGTH bytes0 ∧ get_real_simple_addr c st w = some a ∧ good_dimindex α →
      memory_rel c be stm (sptree.insert n (bvlSem.ByteArray False (APPEND bytes rest)) refs) sp st
        (write_bytearray (word_add a bytes_in_word) bytes m dm be) dm ((v.RefPtr b n, Word w) :: vs) := by replayed

/- HOL4: memory_rel c be stm refs sp st m dm ((RefPtr b n,Word w)::vs) ∧ lookup n refs = SOME (ByteArray F bytes0) ∧
  LENGTH bytes = LENGTH bytes0 ∧ get_real_simple_addr c st w = SOME a ∧ good_dimindex (:α) ⇒
  memory_rel c be stm (insert n (ByteArray F bytes) refs) sp st (write_bytearray (a + bytes_in_word) bytes m dm be) dm
    ((RefPtr b n,Word w)::vs) -/
theorem memory_rel_write_bytearray {α : Type} [Nonempty α] (c : config) (be : Prop) (stm : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (b : Prop) (n : Nat) (w : word α) (vs : List (v × word_loc α)) (bytes0 : List (word (Fin 8))) (bytes : List (word (Fin 8))) (a : word α) :
    memory_rel c be stm refs sp st m dm ((v.RefPtr b n, Word w) :: vs) ∧
        lookup n refs = some (bvlSem.ByteArray False bytes0) ∧
          LENGTH bytes = LENGTH bytes0 ∧ get_real_simple_addr c st w = some a ∧ good_dimindex α →
      memory_rel c be stm (sptree.insert n (bvlSem.ByteArray False bytes) refs) sp st
        (write_bytearray (word_add a bytes_in_word) bytes m dm be) dm ((v.RefPtr b n, Word w) :: vs) := by replayed

/- HOL4: memory_rel c be ts refs old_sp st m dm vars ⇒
  ∃next_free trig_gc sp.
    FLOOKUP st NextFree = SOME (Word next_free) ∧ FLOOKUP st TriggerGC = SOME (Word trig_gc) ∧
    trig_gc − next_free = bytes_in_word * n2w sp ∧ old_sp ≤ sp ∧ memory_rel c be ts refs sp st m dm vars ∧
    (good_dimindex (:α) ⇒ dimindex (:α) DIV 8 * sp < dimword (:α)) -/
theorem memory_rel_space_max {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (old_sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs old_sp st m dm vars →
      ∃ next_free trig_gc sp,
        FLOOKUP st NextFree = some (Word next_free) ∧
          FLOOKUP st TriggerGC = some (Word trig_gc) ∧
            word_sub trig_gc next_free = word_mul bytes_in_word (n2w sp) ∧
              old_sp ≤ sp ∧ memory_rel c be ts refs sp st m dm vars ∧ (good_dimindex α → dimindex α / 8 * sp < dimword α) := by replayed

/- HOL4: get_lowerbits c (Word (ptr_bits c x y)) = ptr_bits c x y ‖ 1w -/
theorem get_lowerbits_ptrbits {α : Type} [Nonempty α] (c : config) (x : Nat) (y : Nat) :
    (get_lowerbits c (Word (ptr_bits c x y)) : word α) = word_or (ptr_bits c x y) (n2w 1) := by replayed

/- HOL4: ∀xs ptr. xs ≠ [] ⇒ LENGTH (append_writes c ptr hdr xs l) = 3 * LENGTH xs -/
theorem append_writes_LENGTH {α : Type} [Nonempty α] (c : config) (hdr : word α) (l : word_loc α) (xs : List (word_loc α)) (ptr : word α) :
    ¬xs = [] → LENGTH (append_writes c ptr hdr xs l) = 3 * LENGTH xs := by
  hol4 ⟨xs ptr⟩ (Induct
  \\ rw_ [append_writes_def])

/- HOL4: ptr_bits c tag len ‖ 1w = ptr_bits c tag len + 1w -/
theorem ptr_bits_or_1_add_1 {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) :
    (word_or (ptr_bits c tag len) (n2w 1) : word α) = word_add (ptr_bits c tag len) (n2w 1) := by replayed

/- HOL4: all_ones (l + b) b = n2w (2 ** l − 1) ≪ b -/
theorem all_ones_n2w {α : Type} [Nonempty α] (l : Nat) (b : Nat) :
    (all_ones (l + b) b : word α) = word_lsl (n2w ((2 : Nat) ^ l - (1 : Nat))) b := by replayed

/- HOL4: w ≪ shift_length conf ‖ ptr_bits conf 0 2 ‖ 1w = w ≪ shift_length conf + ptr_bits conf 0 2 + 1w -/
theorem ptr_bits_lemma {α : Type} [Nonempty α] (w : word α) (conf : config) :
    word_or (word_lsl w (shift_length conf)) (word_or (ptr_bits conf 0 2) (n2w 1)) =
      word_add (word_add (word_lsl w (shift_length conf)) (ptr_bits conf 0 2)) (n2w 1) := by replayed

/- HOL4: 1 < c.len_size ∧ c.len_size + 5 < dimindex (:α) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  decode_length c (n2w (make_header c 0 2)) = 2w ∧ encode_header c 0 2 = SOME (make_header c 0 2) -/
theorem encode_header_lemma {α : Type} [Nonempty α] (c : config) :
    1 < data_to_word.recordtype.config.seldef.len_size c ∧
        data_to_word.recordtype.config.seldef.len_size c + (5 : Nat) < dimindex α ∧
          good_dimindex α ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (decode_length c (n2w (make_header c 0 2)) : word α) = n2w 2 ∧ encode_header c 0 2 = some (make_header c 0 2) := by replayed

/- HOL4: ∀xs ws x w offset init_ptr.
    LENGTH xs = LENGTH ws ∧ good_dimindex (:α) ∧ 1 < c.len_size ∧ c.len_size + 5 < dimindex (:α) ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ∧
    LIST_REL (λv w. word_addr c v = w) (x::xs) (w::ws) ∧
    Word init_ptr = make_cons_ptr c (bytes_in_word * n2w offset) 0 2 ⇒
    word_list (curr + bytes_in_word * n2w offset)
      (append_writes c init_ptr (n2w (make_header c 0 2)) (w::ws) (word_addr c v)) =
    word_heap (curr + bytes_in_word * n2w offset) (list_to_BlockReps c v offset (x::xs)) c -/
theorem append_writes_list_to_BlockReps {α : Type} [Nonempty α] (c : config) (curr : word α) (v : heap_address (word_loc α)) (xs : List (heap_address (word_loc α))) (ws : List (word_loc α)) (x : heap_address (word_loc α)) (w : word_loc α) (offset : Nat) (init_ptr : word α) :
    LENGTH xs = LENGTH ws ∧
        good_dimindex α ∧
          1 < data_to_word.recordtype.config.seldef.len_size c ∧
            data_to_word.recordtype.config.seldef.len_size c + 5 < dimindex α ∧
              arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                word_shift (dimindex α) ≤ shift_length c ∧
                  LIST_REL (fun v w => word_addr c v = w) (x :: xs) (w :: ws) ∧
                    Word init_ptr = make_cons_ptr c (word_mul bytes_in_word (n2w offset)) 0 2 →
      word_list (word_add curr (word_mul bytes_in_word (n2w offset)))
          (append_writes c init_ptr (n2w (make_header c 0 2)) (w :: ws) (word_addr c v)) =
        word_heap (word_add curr (word_mul bytes_in_word (n2w offset))) (list_to_BlockReps c v offset (x :: xs)) c := by replayed

/- HOL4: ∀k tf ts n i x. (∀t. t ∈ FDOM tf ⇒ t < ts) ∧ x < ts ⇒ (bind_each tf ts n i k)⟨x⟩ = tf⟨x⟩ -/
theorem bind_each_eq_tf (k : Nat) (tf : fmap Nat Nat) (ts : Nat) (n : Nat) (i : Nat) (x : Nat) :
    (∀ (t : Nat), IN t (FDOM tf) → t < ts) ∧ x < ts → FAPPLY (bind_each tf ts n i k) x = FAPPLY tf x := by replayed

/- HOL4: ∀n tf ts k i. FDOM (bind_each tf ts k i n) = FDOM tf ∪ {x | ts ≤ x ∧ x < ts + n} -/
theorem bind_each_FDOM (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) :
    FDOM (bind_each tf ts k i n) = UNION (FDOM tf) (GSPEC fun x => (x, ts ≤ x ∧ x < ts + n)) := by replayed

/- HOL4: ∀k tf ts n i x. (∀t. t ∈ FDOM tf ⇒ t < ts) ∧ x < ts ∧ x ∈ FDOM (bind_each tf ts n i k) ⇒ x ∈ FDOM tf -/
theorem bind_each_eq_tf_FDOM (k : Nat) (tf : fmap Nat Nat) (ts : Nat) (n : Nat) (i : Nat) (x : Nat) :
    (∀ (t : Nat), IN t (FDOM tf) → t < ts) ∧ x < ts ∧ IN x (FDOM (bind_each tf ts n i k)) → IN x (FDOM tf) := by
  hol4 ⟨k tf ts n i x⟩ (rw_ [bind_each_FDOM]
  \\ fs [])

/- HOL4: ∀n tf ts k i x. (bind_each tf ts k i n)⟨x⟩ < k ⇒ (bind_each tf ts k i n)⟨x⟩ = tf⟨x⟩ -/
theorem bind_each_eq_lt_FAPPLY (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) (x : Nat) :
    FAPPLY (bind_each tf ts k i n) x < k → FAPPLY (bind_each tf ts k i n) x = FAPPLY tf x := by
  hol4 ⟨n tf ts k i x⟩ (Induct
  \\ rw_ [bind_each_def]
  \\ Cases_on (x = ts)
  \\ fs [bind_each_def, FAPPLY_FUPDATE_THM])

/- HOL4: ∀n tf ts k i x. x ∈ FDOM (bind_each tf ts k i n) ∧ (bind_each tf ts k i n)⟨x⟩ < k ⇒ x ∈ FDOM tf -/
theorem bind_each_eq_lt_FDOM (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) (x : Nat) :
    IN x (FDOM (bind_each tf ts k i n)) ∧ FAPPLY (bind_each tf ts k i n) x < k → IN x (FDOM tf) := by replayed

/- HOL4: ∀n tf ts k i x. i * n + k < (bind_each tf ts k i n)⟨x⟩ ⇒ (bind_each tf ts k i n)⟨x⟩ = tf⟨x⟩ -/
theorem bind_each_eq_gt_FAPPLY (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) (x : Nat) :
    i * n + k < FAPPLY (bind_each tf ts k i n) x → FAPPLY (bind_each tf ts k i n) x = FAPPLY tf x := by replayed

/- HOL4: ∀n tf ts k i x. x ∈ FDOM (bind_each tf ts k i n) ∧ i * n + k < (bind_each tf ts k i n)⟨x⟩ ⇒ x ∈ FDOM tf -/
theorem bind_each_eq_gt_FDOM (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) (x : Nat) :
    IN x (FDOM (bind_each tf ts k i n)) ∧ i * n + k < FAPPLY (bind_each tf ts k i n) x → IN x (FDOM tf) := by replayed

/- HOL4: ∀n tf ts k i x. x ∈ FDOM (bind_each tf ts k i n) ∧ i * n + k ≤ (bind_each tf ts k i n)⟨x⟩ ∧ i ≠ 0 ⇒ x ∈ FDOM tf -/
theorem bind_each_eq_ge_FDOM (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) (x : Nat) :
    IN x (FDOM (bind_each tf ts k i n)) ∧ i * n + k ≤ FAPPLY (bind_each tf ts k i n) x ∧ ¬i = 0 → IN x (FDOM tf) := by
  hol4 ⟨n tf ts k i x⟩ (Induct
  \\ rw_ [bind_each_def, FAPPLY_FUPDATE_THM]
  \\ first_x_assum match_mp_tac
  >- fs [MULT_SUC]
  \\ asm_exists_tac
  \\ rw_ []
  \\ (qsuff_tac (i + (k + i * n) = k + i * Nat.succ n) >- rw_ [])
  \\ rw_ [MULT_SUC])

/- HOL4: ∀k tf ts n i x. (∀t. t ∈ FDOM tf ⇒ t < ts) ∧ ts + k < x ⇒ x ∉ FDOM (bind_each tf ts n i k) -/
theorem bind_each_fdom_limit (k : Nat) (tf : fmap Nat Nat) (ts : Nat) (n : Nat) (i : Nat) (x : Nat) :
    (∀ (t : Nat), IN t (FDOM tf) → t < ts) ∧ ts + k < x → ¬IN x (FDOM (bind_each tf ts n i k)) := by replayed

/- HOL4: ∀n i tf ts1 ts2 k1 k2. ts1 < ts2 ∧ k1 < k2 ⇒ bind_each tf⟨ts1 ↦ k1⟩ ts2 k2 i n = (bind_each tf ts2 k2 i n)⟨ts1 ↦ k1⟩ -/
theorem bind_each_FUPDATE (n : Nat) (i : Nat) (tf : fmap Nat Nat) (ts1 : Nat) (ts2 : Nat) (k1 : Nat) (k2 : Nat) :
    ts1 < ts2 ∧ k1 < k2 → bind_each (FUPDATE tf (ts1, k1)) ts2 k2 i n = FUPDATE (bind_each tf ts2 k2 i n) (ts1, k1) := by replayed

/- HOL4: ∀n tf ts x k1 k2 i.
    (∀t. t ∈ FDOM tf ⇒ t < ts) ∧ x ∈ {x | ts ≤ x ∧ x < ts + n} ∧ k2 ≤ k1 ⇒
    (bind_each tf ts k1 i n)⟨x⟩ − k2 = (bind_each tf ts (k1 − k2) i n)⟨x⟩ -/
theorem bind_each_MINUS (n : Nat) (tf : fmap Nat Nat) (ts : Nat) (x : Nat) (k1 : Nat) (k2 : Nat) (i : Nat) :
    (∀ (t : Nat), IN t (FDOM tf) → t < ts) ∧ IN x (GSPEC fun x => (x, ts ≤ x ∧ x < ts + n)) ∧ k2 ≤ k1 →
      FAPPLY (bind_each tf ts k1 i n) x - k2 = FAPPLY (bind_each tf ts (k1 - k2) i n) x := by replayed

/- HOL4: ∀n a sp b.
    isSomeDataElement (heap_lookup n (a ++ [Unused sp] ++ b)) ⇒
    n < heap_length a ∨ el_length (Unused sp) + heap_length a ≤ n -/
theorem isSomeDataElement_heap_lookup_2 {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (n : Nat) (a : List (heap_element α β)) (sp : Nat) (b : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (APPEND (APPEND a [heap_element.Unused sp]) b)) →
      n < heap_length a ∨ el_length (heap_element.Unused sp : heap_element γ δ) + heap_length a ≤ n := by replayed

/- HOL4: ∀ls n p k1 k2 conf.
    isSomeDataElement (heap_lookup n (list_to_BlockReps conf p k2 ls)) ⇒
    isSomeDataElement (heap_lookup n (list_to_BlockReps conf p k1 ls)) -/
theorem isSomeDataElement_heap_lookup_eq {α β : Type} [Nonempty α] [Nonempty β] (ls : List (heap_address (word_loc α))) (n : Nat) (p : heap_address (word_loc α)) (k1 : Nat) (k2 : Nat) (conf : config) :
    isSomeDataElement
        (heap_lookup n (list_to_BlockReps conf p k2 ls) : Option (heap_element (word_loc α) (tag × List β))) →
      isSomeDataElement
        (heap_lookup n (list_to_BlockReps conf p k1 ls) : Option (heap_element (word_loc α) (tag × List β))) := by
  hol4 ⟨ls n p k1 k2 conf⟩ (Induct
  \\ rw_ [list_to_BlockReps_def]
  \\ every_case_tac
  \\ fs [heap_lookup_def]
  \\ every_case_tac
  \\ fs [heap_lookup_def, isSomeDataElement_def, BlockRep_def, el_length_def]
  \\ first_x_assum match_mp_tac
  \\ asm_exists_tac
  \\ rw_ [])

/- HOL4: ∀l tf ts x p k conf.
    l ≠ [] ∧ x ∈ {x | ts ≤ x ∧ x < ts + LENGTH l} ∧ (∀t. t ∈ FDOM tf ⇒ t < ts) ⇒
    isSomeDataElement (heap_lookup (bind_each tf ts 0 3 (LENGTH l))⟨x⟩ (list_to_BlockReps conf p k l)) -/
theorem bind_each_isSomeDataElement {α β : Type} [Nonempty α] [Nonempty β] (l : List (heap_address (word_loc α))) (tf : fmap Nat Nat) (ts : Nat) (x : Nat) (p : heap_address (word_loc α)) (k : Nat) (conf : config) :
    (¬l = [] ∧ IN x (GSPEC fun x => (x, ts ≤ x ∧ x < ts + LENGTH l)) ∧ ∀ (t : Nat), IN t (FDOM tf) → t < ts) →
      isSomeDataElement
        (heap_lookup (FAPPLY (bind_each tf ts 0 3 (LENGTH l)) x) (list_to_BlockReps conf p k l) :
          Option (heap_element (word_loc α) (tag × List β))) := by replayed

/- HOL4: ∀n x y tf ts k i.
    (bind_each tf ts k i n)⟨x⟩ = (bind_each tf ts k i n)⟨y⟩ ∧ i ≠ 0 ∧ x ∈ {x | ts ≤ x ∧ x < ts + n} ∧ x ∉ FDOM tf ∧
    y ∈ {x | ts ≤ x ∧ x < ts + n} ∧ y ∉ FDOM tf ⇒
    x = y -/
theorem bind_each_eq_INJ (n : Nat) (x : Nat) (y : Nat) (tf : fmap Nat Nat) (ts : Nat) (k : Nat) (i : Nat) :
    FAPPLY (bind_each tf ts k i n) x = FAPPLY (bind_each tf ts k i n) y ∧
        ¬i = 0 ∧
          IN x (GSPEC fun x => (x, ts ≤ x ∧ x < ts + n)) ∧
            ¬IN x (FDOM tf) ∧ IN y (GSPEC fun x => (x, ts ≤ x ∧ x < ts + n)) ∧ ¬IN y (FDOM tf) →
      x = y := by replayed

/- HOL4: ∀xs ts refs t. {x | ts ≤ x ∧ x < ts + LENGTH xs} ⊆ all_ts refs [list_to_v ts t xs] -/
theorem all_ts_list_to_v_SUBSET (xs : List v) (ts : Nat) (refs : spt (ref v)) (t : v) :
    SUBSET (GSPEC fun x => (x, ts ≤ x ∧ x < ts + LENGTH xs)) (all_ts refs [list_to_v ts t xs]) := by
  hol4 ⟨xs ts refs t⟩ (Induct
  \\ rw_ [list_to_v_def, all_ts_cons]
  \\ fs [SUBSET_DEF]
  \\ Cases_on h
  \\ rw_ [all_ts_cons_no_block]
  \\ Cases_on (x = ts)
  \\ rw_ []
  \\ rw_ [all_ts_cons]
  \\ Cases_on (x = n0)
  \\ rw_ []
  \\ rw_ [all_ts_append])

/- HOL4: ∀refs t xs stack ts. all_ts refs (t::(xs ++ stack)) ⊆ all_ts refs (list_to_v ts t xs::stack) -/
theorem all_ts_SUBSET_list_to_v (refs : spt (ref v)) (t : v) (xs : List v) (stack : List v) (ts : Nat) :
    SUBSET (all_ts refs (t :: APPEND xs stack)) (all_ts refs (list_to_v ts t xs :: stack)) := by replayed

/- HOL4: ∀refs t xs stack ts. {x | ts ≤ x ∧ x < ts + LENGTH xs} ⊆ all_ts refs (list_to_v ts t xs::stack) -/
theorem new_all_ts_SUBSET_list_to_v (refs : spt (ref v)) (t : v) (xs : List v) (stack : List v) (ts : Nat) :
    SUBSET (GSPEC fun x => (x, ts ≤ x ∧ x < ts + LENGTH xs)) (all_ts refs (list_to_v ts t xs :: stack)) := by replayed

/- HOL4: ∀tf k ts h. FDOM tf ⊆ {n | n < ts} ⇒ FDOM (bind_each tf ts h n k) ⊆ {n | n < ts + k} -/
theorem FDOM_bind_each_lemma (n : Nat) (tf : fmap Nat Nat) (k : Nat) (ts : Nat) (h : Nat) :
    SUBSET (FDOM tf) (GSPEC fun n => (n, n < ts)) → SUBSET (FDOM (bind_each tf ts h n k)) (GSPEC fun n => (n, n < ts + k)) := by replayed

/- HOL4: ∀xs stack ts t t1 a1 xs1.
    t1 < ts ∧ MEM (Block t1 a1 xs1) (v_all_vs (list_to_v ts t xs::stack)) ⇒
    MEM (Block t1 a1 xs1) (v_all_vs (t::(xs ++ stack))) -/
theorem v_all_vs_list_to_v1 (xs : List v) (stack : List v) (ts : Nat) (t : v) (t1 : Nat) (a1 : Nat) (xs1 : List v) :
    t1 < ts ∧ MEM (v.Block t1 a1 xs1) (v_all_vs (list_to_v ts t xs :: stack)) →
      MEM (v.Block t1 a1 xs1) (v_all_vs (t :: APPEND xs stack)) := by replayed

/- HOL4: blocks_unique ts (all_vs refs (t::(xs ++ stack))) ∧ t' ≥ ts ∧ xs1 ≠ [] ⇒
  Block t' a1 xs1 ∉ all_vs refs (t::(xs ++ stack)) -/
theorem blocks_unique_GT_ts (ts : Nat) (refs : spt (ref v)) (t : v) (xs : List v) (stack : List v) (t' : Nat) (xs1 : List v) (a1 : Nat) :
    blocks_unique ts (all_vs refs (t :: APPEND xs stack)) ∧ t' ≥ ts ∧ ¬xs1 = [] →
      ¬IN (v.Block t' a1 xs1) (all_vs refs (t :: APPEND xs stack)) := by
  hol4 ⟨⟩ (rw_ []
  \\ gvs [blocks_unique_def]
  \\ (CCONTR_TAC \\ pop_assum assume_tac)
  \\ gvs []
  \\ first_x_assum drule
  \\ gvs []
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ∀xs t t' a2 xs2 h stack refs.
    Block t' a2 xs2 ∉ all_vs refs (t::h::(xs ++ stack)) ⇒
    ∀m. m > 0 ⇒ ¬MEM (Block t' a2 xs2) (v_all_vs [list_to_v (t' + m) t xs]) -/
theorem Block_NOT_IN_all_vs (xs : List v) (t : v) (t' : Nat) (a2 : Nat) (xs2 : List v) (h : v) (stack : List v) (refs : spt (ref v)) :
    ¬IN (v.Block t' a2 xs2) (all_vs refs (t :: h :: APPEND xs stack)) →
      ∀ (m : Nat), m > 0 → ¬MEM (v.Block t' a2 xs2) (v_all_vs [list_to_v (t' + m) t xs]) := by replayed

/- HOL4: ∀xs t' a1 a2 xs1 xs2 ts t stack refs.
    MEM (Block t' a1 xs1) (v_all_vs (list_to_v ts t xs::stack)) ∧ xs1 ≠ [] ∧
    MEM (Block t' a2 xs2) (v_all_vs (list_to_v ts t xs::stack)) ∧ xs2 ≠ [] ∧
    Block t' a1 xs1 ∉ all_vs refs (t::(xs ++ stack)) ∧ Block t' a2 xs2 ∉ all_vs refs (t::(xs ++ stack)) ⇒
    a1 = a2 ∧ xs1 = xs2 ∧ t' < ts + LENGTH xs -/
theorem v_all_vs_list_to_v2 (xs : List v) (t' : Nat) (a1 : Nat) (a2 : Nat) (xs1 : List v) (xs2 : List v) (ts : Nat) (t : v) (stack : List v) (refs : spt (ref v)) :
    MEM (v.Block t' a1 xs1) (v_all_vs (list_to_v ts t xs :: stack)) ∧
        ¬xs1 = [] ∧
          MEM (v.Block t' a2 xs2) (v_all_vs (list_to_v ts t xs :: stack)) ∧
            ¬xs2 = [] ∧
              ¬IN (v.Block t' a1 xs1) (all_vs refs (t :: APPEND xs stack)) ∧
                ¬IN (v.Block t' a2 xs2) (all_vs refs (t :: APPEND xs stack)) →
      a1 = a2 ∧ xs1 = xs2 ∧ t' < ts + LENGTH xs := by replayed

/- HOL4: blocks_unique ts (all_vs refs (t::(xs ++ stack))) ⇒
  blocks_unique (ts + LENGTH xs) (all_vs refs (list_to_v ts t xs::stack)) -/
theorem blocks_unique_cons_multi (ts : Nat) (refs : spt (ref v)) (t : v) (xs : List v) (stack : List v) :
    blocks_unique ts (all_vs refs (t :: APPEND xs stack)) →
      blocks_unique (ts + LENGTH xs) (all_vs refs (list_to_v ts t xs :: stack)) := by replayed

/- HOL4: abs_ml_inv conf (t::xs ++ stack) refs (roots,heap,be,a,sp,sp1,gens) limit ts ∧ 3 * LENGTH xs ≤ sp ∧ xs ≠ [] ⇒
  ∃rt rs roots2 heap1 heap2.
    (let
       Allocd = list_to_BlockReps conf rt a rs
     in
       roots = rt::rs ++ roots2 ∧ LENGTH rs = LENGTH xs ∧ heap = heap1 ++ heap_expand (sp + sp1) ++ heap2 ∧
       a = heap_length heap1 ∧
       abs_ml_inv conf (list_to_v ts t xs::stack) refs
         (Pointer a (Word (ptr_bits conf cons_tag 2))::roots2,
          heap1 ++ Allocd ++ heap_expand (sp + sp1 − heap_length Allocd) ++ heap2,be,a + heap_length Allocd,
          sp − heap_length Allocd,sp1,gens) limit (ts + LENGTH xs)) -/
theorem cons_multi_thm {α : Type} [Nonempty α] (conf : config) (t : v) (xs : List v) (stack : List v) (refs : spt (ref v)) (roots : List (heap_address (word_loc α))) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (be : Prop) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (ts : Nat) :
    abs_ml_inv conf (APPEND (t :: xs) stack) refs (roots, heap, be, a, sp, sp1, gens) limit ts ∧
        3 * LENGTH xs ≤ sp ∧ ¬xs = [] →
      ∃ rt rs roots2 heap1 heap2,
        let Allocd := list_to_BlockReps conf rt a rs;
        roots = APPEND (rt :: rs) roots2 ∧
          LENGTH rs = LENGTH xs ∧
            heap = APPEND (APPEND heap1 (heap_expand (sp + sp1))) heap2 ∧
              a = heap_length heap1 ∧
                abs_ml_inv conf (list_to_v ts t xs :: stack) refs
                  (heap_address.Pointer a (Word (ptr_bits conf cons_tag 2)) :: roots2,
                    APPEND (APPEND (APPEND heap1 Allocd) (heap_expand (sp + sp1 - heap_length Allocd))) heap2, be,
                    a + heap_length Allocd, sp - heap_length Allocd, sp1, gens)
                  limit (ts + LENGTH xs) := by replayed

/- HOL4: memory_rel c be ts refs sp st m1 dm ((v,h)::ZIP (in1,ws) ++ vars) ∧
  (word_list next_free (append_writes c init_ptr (n2w (make_header c 0 2)) ws h) * SEP_T) (fun2set (m1,dm)) ∧
  1 < c.len_size ∧ LENGTH in1 = LENGTH ws ∧ in1 ≠ [] ∧ 3 * LENGTH in1 ≤ sp ∧ good_dimindex (:α) ∧
  Word init_ptr = make_cons_ptr c (next_free − curr) 0 2 ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
  FLOOKUP st NextFree = SOME (Word next_free) ⇒
  memory_rel c be (ts + LENGTH in1) refs (sp − 3 * LENGTH in1)
    st⟨NextFree ↦ Word (next_free + bytes_in_word * n2w (3 * LENGTH in1))⟩ m1 dm
    ((list_to_v ts v in1,Word init_ptr)::vars) -/
theorem memory_rel_append {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m1 : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (h : word_loc α) (in1 : List dataSem.v) (ws : List (word_loc α)) (vars : List (dataSem.v × word_loc α)) (next_free : word α) (init_ptr : word α) (curr : word α) :
    memory_rel c be ts refs sp st m1 dm (APPEND ((v, h) :: ZIP (in1, ws)) vars) ∧
        STAR (word_list next_free (append_writes c init_ptr (n2w (make_header c 0 2)) ws h)) SEP_T (fun2set (m1, dm)) ∧
          1 < data_to_word.recordtype.config.seldef.len_size c ∧
            LENGTH in1 = LENGTH ws ∧
              ¬in1 = [] ∧
                3 * LENGTH in1 ≤ sp ∧
                  good_dimindex α ∧
                    Word init_ptr = make_cons_ptr c (word_sub next_free curr) 0 2 ∧
                      FLOOKUP st CurrHeap = some (Word curr) ∧ FLOOKUP st NextFree = some (Word next_free) →
      memory_rel c be (ts + LENGTH in1) refs (sp - 3 * LENGTH in1)
        (FUPDATE st (NextFree, Word (word_add next_free (word_mul bytes_in_word (n2w (3 * LENGTH in1)))))) m1 dm
        ((list_to_v ts v in1, Word init_ptr) :: vars) := by replayed

/- HOL4: v_inv c v refs (y,f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ⇒
  ∃p ys. y = Pointer p (Word (ptr_bits c cons_tag 2)) ∧ heap_lookup p heap = SOME (BlockRep cons_tag ys) -/
theorem v_inv_v_to_list_lemma {α : Type} [Nonempty α] (c : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (y : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (vs : List dataSem.v) :
    v_inv c v refs (y, f, tf, heap) ∧ v_to_list v = some vs ∧ ¬vs = [] →
      ∃ p ys, y = heap_address.Pointer p (Word (ptr_bits c cons_tag 2)) ∧ heap_lookup p heap = some (BlockRep cons_tag ys) := by replayed

/- HOL4: ∀vs ptr ps v ts.
    v_inv c v refs (Pointer ptr (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ∧
    walk c heap ptr (LENGTH vs) = ps ⇒
    LENGTH ps = LENGTH vs -/
theorem walk_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (vs : List v) (ptr : Nat) (ps : List Nat) (v : dataSem.v) (ts : α) :
    v_inv c v refs (heap_address.Pointer ptr (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] ∧ walk c heap ptr (LENGTH vs) = ps →
      LENGTH ps = LENGTH vs := by replayed

/- HOL4: heap_length [BlockRep tag [x; y]] = 3 -/
theorem BlockRep_heap_length {α β : Type} [Nonempty α] [Nonempty β] (tag : Nat) (x : heap_address α) (y : heap_address α) :
    heap_length ([BlockRep tag [x, y]] : List (heap_element α (data_to_word_memoryProof.tag × List β))) = 3 := by
  hol4 ⟨⟩ (EVAL_TAC)
attribute [hol_ss] BlockRep_heap_length

/- HOL4: ALL_DISTINCT xs ⇒ LENGTH (FILTER ($¬ ∘ P) xs) + LENGTH (FILTER P xs) = LENGTH xs -/
theorem ALL_DISTINCT_FILTER_LENGTH {α : Type} [Nonempty α] (xs : List α) (P : α → Prop) :
    ALL_DISTINCT xs → LENGTH (FILTER ((fun x => ¬x) ∘ P) xs) + LENGTH (FILTER P xs) = LENGTH xs := by replayed

/- HOL4: ∀ps heap.
    ALL_DISTINCT ps ∧ EVERY (λp. ∃x y. heap_lookup p heap = SOME (BlockRep cons_tag [x; y])) ps ⇒
    3 * LENGTH ps ≤ heap_length heap -/
theorem heap_length_Blocks {α : Type} [Nonempty α] (ps : List Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) :
    ALL_DISTINCT ps ∧ EVERY (fun p => ∃ x y, heap_lookup p heap = some (BlockRep cons_tag [x, y])) ps →
      3 * LENGTH ps ≤ heap_length heap := by replayed

/- HOL4: ∀vs p ps v ts.
    v_inv c v refs (Pointer p (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ∧
    walk c heap p (LENGTH vs) = ps ⇒
    EVERY (λp. ∃x y. heap_lookup p heap = SOME (BlockRep cons_tag [x; y])) ps -/
theorem walk_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (vs : List v) (p : Nat) (ps : List Nat) (v : dataSem.v) (ts : α) :
    v_inv c v refs (heap_address.Pointer p (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] ∧ walk c heap p (LENGTH vs) = ps →
      EVERY (fun p => ∃ x y, heap_lookup p heap = some (BlockRep cons_tag [x, y])) ps := by replayed

/- HOL4: v_inv c v refs (Pointer ptr (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ⇒
  MEM ptr (walk c heap ptr (LENGTH vs)) -/
theorem walk_MEM {α : Type} [Nonempty α] (c : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (ptr : Nat) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (vs : List dataSem.v) :
    v_inv c v refs (heap_address.Pointer ptr (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] →
      MEM ptr (walk c heap ptr (LENGTH vs)) := by replayed

/- HOL4: ∀vs ptr ps v ts.
    v_inv c v refs (Pointer ptr (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ∧
    walk c heap ptr (LENGTH vs) = ps ⇒
    ∀n. SUC n < LENGTH vs ⇒
        ∃x. heap_lookup ps❲n❳ heap = SOME (BlockRep cons_tag [x; Pointer ps❲SUC n❳ (Word (ptr_bits c cons_tag 2))]) -/
theorem walk_EL {α β : Type} [Nonempty α] [Nonempty β] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (vs : List v) (ptr : Nat) (ps : List Nat) (v : dataSem.v) (ts : α) :
    v_inv c v refs (heap_address.Pointer ptr (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] ∧ walk c heap ptr (LENGTH vs) = ps →
      ∀ (n : Nat),
        Nat.succ n < LENGTH vs →
          ∃ x,
            heap_lookup (EL n ps) heap =
              some (BlockRep cons_tag [x, heap_address.Pointer (EL (Nat.succ n) ps) (Word (ptr_bits c cons_tag 2))]) := by replayed

/- HOL4: ∀xs x ys v1 v2 ts1 ts2.
    v_inv c v1 refs (x,f,tf,heap) ∧ v_inv c v2 refs (x,f,tf,heap) ∧ v_to_list v1 = SOME xs ∧ v_to_list v2 = SOME ys ⇒
    LENGTH xs = LENGTH ys -/
theorem v_to_list_same_LENGTH {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (xs : List v) (x : heap_address (word_loc α)) (ys : List v) (v1 : v) (v2 : v) (ts1 : β) (ts2 : γ) :
    v_inv c v1 refs (x, f, tf, heap) ∧
        v_inv c v2 refs (x, f, tf, heap) ∧ v_to_list v1 = some xs ∧ v_to_list v2 = some ys →
      LENGTH xs = LENGTH ys := by replayed

/- HOL4: ∀vs ptr ps k v ts.
    v_inv c v refs (Pointer ptr (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ∧
    walk c heap ptr (LENGTH vs) = ps ∧ ALL_DISTINCT ps ∧ k < LENGTH vs ⇒
    v_inv c (THE (block_drop k v)) refs (Pointer ps❲k❳ (Word (ptr_bits c cons_tag 2)),f,tf,heap) -/
theorem v_to_list_DROP {α β : Type} [Nonempty α] [Nonempty β] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (vs : List v) (ptr : Nat) (ps : List Nat) (k : Nat) (v : dataSem.v) (ts : α) :
    v_inv c v refs (heap_address.Pointer ptr (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] ∧ walk c heap ptr (LENGTH vs) = ps ∧ ALL_DISTINCT ps ∧ k < LENGTH vs →
      v_inv c (THE (block_drop k v)) refs (heap_address.Pointer (EL k ps) (Word (ptr_bits c cons_tag 2)), f, tf, heap) := by replayed

/- HOL4: ∀n v vs. v_to_list v = SOME vs ∧ n < LENGTH vs ⇒ v_to_list (THE (block_drop n v)) = SOME (DROP n vs) -/
theorem block_drop_DROP (n : Nat) (v : dataSem.v) (vs : List dataSem.v) :
    v_to_list v = some vs ∧ n < LENGTH vs → v_to_list (THE (block_drop n v)) = some (DROP n vs) := by replayed

/- HOL4: ∀vs ptr ps v ts.
    v_inv c v refs (Pointer ptr (Word (ptr_bits c cons_tag 2)),f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ∧
    walk c heap ptr (LENGTH vs) = ps ⇒
    ALL_DISTINCT ps -/
theorem walk_ALL_DISTINCT {α β : Type} [Nonempty α] [Nonempty β] (c : config) (refs : spt (ref v)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (vs : List v) (ptr : Nat) (ps : List Nat) (v : dataSem.v) (ts : α) :
    v_inv c v refs (heap_address.Pointer ptr (Word (ptr_bits c cons_tag 2)), f, tf, heap) ∧
        v_to_list v = some vs ∧ ¬vs = [] ∧ walk c heap ptr (LENGTH vs) = ps →
      ALL_DISTINCT ps := by replayed

/- HOL4: v_inv c v refs (x,f,tf,heap) ∧ v_to_list v = SOME vs ∧ vs ≠ [] ⇒ 3 * LENGTH vs ≤ heap_length heap -/
theorem v_to_list_heap_length {α : Type} [Nonempty α] (c : config) (v : dataSem.v) (refs : spt (ref dataSem.v)) (x : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (vs : List dataSem.v) :
    v_inv c v refs (x, f, tf, heap) ∧ v_to_list v = some vs ∧ ¬vs = [] → 3 * LENGTH vs ≤ heap_length heap := by replayed

/- HOL4: memory_rel c be ts refs sp0 st m dm ((v,w)::vars) ∧ v_to_list v = SOME xs ∧ good_dimindex (:α) ⇒
  3 * (LENGTH xs + 1) * (dimindex (:α) DIV 8) < dimword (:α) -/
theorem memory_rel_list_limit {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp0 : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) (xs : List dataSem.v) :
    memory_rel c be ts refs sp0 st m dm ((v, w) :: vars) ∧ v_to_list v = some xs ∧ good_dimindex α →
      3 * (LENGTH xs + 1) * (dimindex α / 8) < dimword α := by replayed

/- HOL4: c.len_size + 9 < dimindex (:α) ⇒ 1024 * w2n (decode_length c header) < dimword (:α) -/
theorem decode_length_size_bound {α : Type} [Nonempty α] (c : config) (header : word α) :
    data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α → 1024 * w2n (decode_length c header) < dimword α := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((v,w)::vars) ⇒ ∀header. 1024 * w2n (decode_length c header) < dimword (:α) -/
theorem memory_rel_header_length_bound {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (v : dataSem.v) (w : word_loc α) (vars : List (dataSem.v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v, w) :: vars) →
      ∀ (header : word α), 1024 * w2n (decode_length c header) < dimword α := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ irule decode_length_size_bound
  \\ fs [memory_rel_def, heap_in_memory_store_def])

/- HOL4: good_dimindex (:α) ∧ memory_rel c be ts refs sp st m dm ((witness,value)::vars) ∧
  smallnum_witness_length refs witness = SOME len ⇒
  4 * len < dimword (:α) -/
theorem memory_rel_smallnum_witness_length {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (witness : v) (value : word_loc α) (vars : List (v × word_loc α)) (len : Nat) :
    good_dimindex α ∧
        memory_rel c be ts refs sp st m dm ((witness, value) :: vars) ∧ smallnum_witness_length refs witness = some len →
      4 * len < dimword α := by replayed

/- HOL4: good_dimindex (:α) ∧ memory_rel c be ts refs sp st m dm ((witness,value)::vars) ∧
  smallnum_witness_length refs witness = SOME len ∧ index_in_bounds (SOME len) i ⇒
  small_int (dimindex (:α)) i -/
theorem memory_rel_index_in_bounds_small_int {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (witness : v) (value : word_loc α) (vars : List (v × word_loc α)) (len : Nat) (i : Int) :
    good_dimindex α ∧
        memory_rel c be ts refs sp st m dm ((witness, value) :: vars) ∧
          smallnum_witness_length refs witness = some len ∧ index_in_bounds (some len) i →
      small_int (dimindex α) i := by
  hol4 ⟨⟩ (strip_tac
  \\ drule_all memory_rel_smallnum_witness_length
  \\ strip_tac
  \\ qpat_x_assum (4 * len < dimword (α)) (simped [GSYM integer.INT_LT] mp_tac)
  \\ fs [misc.good_dimindex_def, semanticPrimitives.index_in_bounds_def, small_int_def, dimword_def]
  \\ decide_tac)

/- HOL4: do_part map0 h refs (SOME ts) = (x,s1,ts1) ⇒ ∃ts'. ts1 = SOME ts' -/
theorem do_part_SOME_IMP_SOME {α : Type} [Nonempty α] (map0 : Nat → v) (h : const_part) (refs : spt (ref α)) (ts : Nat) (x : v) (s1 : spt (ref α)) (ts1 : Option Nat) :
    do_part map0 h refs (some ts) = (x, s1, ts1) → ∃ ts', ts1 = some ts' := by
  hol4 ⟨⟩ (Cases_on h
  \\ rw_ [do_part_def])

/- HOL4: memory_rel c be ts refs sp st m dm ((b,w)::MAP (λk. (map0 k,map0' k)) ks ++ vars) ⇒
  memory_rel c be ts refs sp st m dm (MAP (λk. (map0⦇i ↦ b⦈ k,map0'⦇i ↦ w⦈ k)) ks ++ vars) -/
theorem memory_rel_IMP_MAP_UPDATE {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (b : v) (w : word_loc α) (map0 : β → v) (map0' : β → word_loc α) (ks : List β) (vars : List (v × word_loc α)) (i : β) :
    memory_rel c be ts refs sp st m dm (APPEND ((b, w) :: MAP (fun k => (map0 k, map0' k)) ks) vars) →
      memory_rel c be ts refs sp st m dm (APPEND (MAP (fun k => (UPDATE i b map0 k, UPDATE i w map0' k)) ks) vars) := by
  hol4 ⟨⟩ (match_mp_tac memory_rel_rearrange
  \\ fs [MEM_MAP]
  \\ rw_ [APPLY_UPDATE_THM]
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀xs. ZIP (MAP f xs,MAP g xs) = MAP (λk. (f k,g k)) xs -/
theorem ZIP_MAP_MAP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : α → β) (g : α → γ) (xs : List α) :
    ZIP (MAP f xs, MAP g xs) = MAP (fun k => (f k, g k)) xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [])

/- HOL4: ∀n m. good_dimindex (:α) ∧ n ≤ m ⇒ SUC (LENGTH (n2mw n)) ≤ num_size m -/
theorem LENGTH_n2mw_LE_num_size {α : Type} [Nonempty α] (n : Nat) (m : Nat) :
    good_dimindex α ∧ n ≤ m → Nat.succ (LENGTH (n2mw n : List (word α))) ≤ num_size m := by replayed

/- HOL4: (LEAST ptr. ptr ∉ domain refs) ∉ domain refs -/
theorem least_notin_domain {α : Type} [Nonempty α] (refs : spt α) :
    ¬IN (LEAST fun ptr => ¬IN ptr (domain refs)) (domain refs) := by replayed

/- HOL4: ∀parts i st free curr sp map0 map0' refs ts refs1 v m v ws.
    do_build map0 i parts refs (SOME ts) = (v,refs1,SOME ts1) ∧
    build_words c map0' i parts (free − curr) = SOME (w,ws) ∧ SUM (MAP part_space_req parts) ≤ sp ∧
    FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (∀ks. memory_rel c be ts refs sp st m dm (MAP (λk. (map0 k,map0' k)) ks ++ vars)) ∧ good_dimindex (:α) ⇒
    ∃m1.
      (let
         nf = free + bytes_in_word * n2w (LENGTH ws)
       in
         memory_rel c be ts1 refs1 (sp − LENGTH ws) st⟨NextFree ↦ Word nf⟩ m1 dm ((v,w)::vars) ∧
         store_list free ws m dm = SOME m1) -/
theorem memory_rel_do_build {α β : Type} [Nonempty α] [Nonempty β] (ts1 : Nat) (c : config) (w : word_loc α) (be : Prop) (dm : word α → Prop) (vars : List (v × word_loc α)) (parts : List const_part) (i : Nat) (st : fmap store_name (word_loc α)) (free : word α) (curr : word α) (sp : Nat) (map0 : Nat → v) (map0' : Nat → word_loc α) (refs : spt (ref v)) (ts : Nat) (refs1 : spt (ref v)) (v : β) (m : word α → word_loc α) :
    ∀ (v : dataSem.v) (ws : List (word_loc α)),
      do_build map0 i parts refs (some ts) = (v, refs1, some ts1) ∧
          build_words c map0' i parts (word_sub free curr) = some (w, ws) ∧
            SUM (MAP part_space_req parts) ≤ sp ∧
              FLOOKUP st NextFree = some (Word free) ∧
                FLOOKUP st CurrHeap = some (Word curr) ∧
                  (∀ (ks : List Nat),
                      memory_rel c be ts refs sp st m dm (APPEND (MAP (fun k => (map0 k, map0' k)) ks) vars)) ∧
                    good_dimindex α →
        ∃ m1,
          let nf := word_add free (word_mul bytes_in_word (n2w (LENGTH ws)));
          memory_rel c be ts1 refs1 (sp - LENGTH ws) (FUPDATE st (NextFree, Word nf)) m1 dm ((v, w) :: vars) ∧
            store_list free ws m dm = some m1 := by replayed

/- HOL4: (∀i. k ≤ i ∧ i < dimindex (:α) ⇒ ¬w ' i) ⇒ w && n ≪ k = 0w -/
theorem word_and_lsr_0 {α : Type} [Nonempty α] (k : Nat) (w : word α) (n : word α) :
    (∀ (i : Nat), k ≤ i ∧ i < dimindex α → ¬fcp_index w i) → word_and w (word_lsl n k) = n2w 0 := by
  hol4 ⟨⟩ (fs [fcp.CART_EQ, word_and_def, fcp.FCP_BETA, word_lsl_def]
  \\ rw_ []
  \\ res_tac
  \\ Cases_on (i < k)
  \\ fs [word_0])

/- HOL4: byte_aligned w ∧ good_dimindex (:α) ⇒ ∃v. w = v ≪ shift (dimindex (:α)) -/
theorem byte_aligned_IMP_shift {α : Type} [Nonempty α] (w : word α) :
    byte_aligned w ∧ good_dimindex α → ∃ v, w = word_lsl v (word_shift (dimindex α)) := by replayed

/- HOL4: byte_aligned n ∧ good_dimindex (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ⇒
  make_cons_ptr c n tag len =
  Word (n ≪ (shift_length c − shift (dimindex (:α))) + get_lowerbits c (Word (ptr_bits c tag len))) -/
theorem make_cons_ptr_add {α : Type} [Nonempty α] (n : word α) (c : config) (tag : Nat) (len : Nat) :
    byte_aligned n ∧ good_dimindex α ∧ word_shift (dimindex α) ≤ shift_length c →
      make_cons_ptr c n tag len =
        Word
          (word_add (word_lsl n (shift_length c - word_shift (dimindex α))) (get_lowerbits c (Word (ptr_bits c tag len)))) := by replayed

/- HOL4: byte_aligned n ∧ good_dimindex (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ⇒
  make_ptr c n tag len = Word (n ≪ (shift_length c − shift (dimindex (:α))) + 1w) -/
theorem make_ptr_add {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : word α) (c : config) (tag : β) (len : γ) :
    byte_aligned n ∧ good_dimindex α ∧ word_shift (dimindex α) ≤ shift_length c →
      make_ptr c n tag len = Word (word_add (word_lsl n (shift_length c - word_shift (dimindex α))) (n2w 1)) := by replayed

/- HOL4: i2w (-i − 1) = ¬i2w i -/
theorem i2w_not {α : Type} [Nonempty α] (i : Int) : (i2w (-i - int_of_num 1) : word α) = word_1comp (i2w i) := by replayed

/- HOL4: i2w (int_not i) = ¬i2w i -/
theorem i2w_int_not {α : Type} [Nonempty α] (i : Int) : (i2w (int_not i) : word α) = word_1comp (i2w i) := by
  hol4 ⟨⟩ (simp_ [int_not_def, i2w_not])

/- HOL4: b < dimindex (:α) ⇒ (i2w i ' b ⇔ int_bit b i) -/
theorem i2w_bits {α : Type} [Nonempty α] (b : Nat) (i : Int) :
    b < dimindex α → fcp_index (i2w i : word α) b = int_bit b i := by replayed

/- HOL4: i2w (int_or i j) = i2w i ‖ i2w j -/
theorem i2w_int_or {α : Type} [Nonempty α] (i : Int) (j : Int) :
    (i2w (int_or i j) : word α) = word_or (i2w i) (i2w j) := by
  hol4 ⟨⟩ (rw_ [fcp.CART_EQ, word_or_def, fcp.FCP_BETA]
  \\ fs [i2w_bits, int_bit_or])

/- HOL4: i2w (all_ones m n) = all_ones m n -/
theorem compiler_all_ones_i2w {α : Type} [Nonempty α] (m : Nat) (n : Nat) :
    (i2w (data_to_word.all_ones m n) : word α) = all_ones m n := by
  hol4 ⟨⟩ (Cases_on (m ≤ n)
  >- simp_ [data_to_word.all_ones_def, all_ones_def, integer_word.i2w_pos]
  \\ simp_ [data_to_word.all_ones_def, integer_word.i2w_pos]
  \\ hol_have (m = (m - n) + n) by_ decide_tac
  \\ qabbrev_tac l = (m - n)
  \\ gvs []
  \\ hol_have (2 ^ l * 2 ^ n - 2 ^ n = (2 ^ l - 1) * 2 ^ n) by_ simp_ [RIGHT_SUB_DISTRIB]
  \\ simp_ [all_ones_n2w, EXP_ADD, GSYM word_mul_n2w, WORD_MUL_LSL])

/- HOL4: i2w (maxout_bits n r k) = maxout_bits n r k -/
theorem compiler_maxout_bits_i2w {α : Type} [Nonempty α] (n : Nat) (r : Nat) (k : Nat) :
    (i2w (data_to_word.maxout_bits n r k) : word α) = maxout_bits n r k := by replayed

/- HOL4: i2w (ptr_bits c tag len) = ptr_bits c tag len -/
theorem compiler_ptr_bits_i2w {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) :
    (i2w (data_to_word.ptr_bits c tag len) : word α) = ptr_bits c tag len := by
  hol4 ⟨⟩ (simp_ [data_to_word.ptr_bits_def, ptr_bits_def, i2w_int_or, compiler_maxout_bits_i2w])

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒ Word (i2w (make_ptr c off tag len)) = make_ptr c (i2w off) tag len -/
theorem compiler_make_ptr_i2w {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (c : config) (off : Int) (tag : β) (len : γ) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (Word (i2w (data_to_word.make_ptr c off tag len)) : word_loc α) = make_ptr c (i2w off) tag len := by replayed

/- HOL4: ∀n. dimindex (:α) = dimindex (:β) ⇒ MAP w2w (n2mw n) = n2mw n -/
theorem n2mw_same_width {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β → (MAP (w2w : word β → word α) (n2mw n) : List (word α)) = n2mw n := by replayed

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ MAP (i2w ∘ w2i) (n2mw n) = n2mw n -/
theorem n2mw_w2i_i2w {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β → (MAP ((i2w : Int → word α) ∘ w2i : word β → word α) (n2mw n) : List (word α)) = n2mw n := by replayed

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ LENGTH (n2mw n) = LENGTH (n2mw n) -/
theorem n2mw_length_same_width {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β → LENGTH (n2mw n : List (word α)) = LENGTH (n2mw n : List (word β)) := by replayed

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ MAP (λx. Word (i2w (w2i x))) (n2mw n) = MAP Word (n2mw n) -/
theorem n2mw_project_words {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β →
      (MAP (fun (x : word β) => (Word (i2w (w2i x)) : word_loc α)) (n2mw n) : List (word_loc α)) =
        MAP (Word : word α → word_loc α) (n2mw n) := by replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒ MAP (λi. Word (i2w i)) (write_bytes c bs (REPLICATE n 0)) = MAP Word (write_bytes bs (REPLICATE n 0w) c.be) -/
theorem compiler_write_bytes_words {α : Type} [Nonempty α] (c : config) (bs : List (word (Fin 8))) (n : Nat) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (MAP (fun i => Word (i2w i)) (data_to_word.write_bytes c bs (REPLICATE n (int_of_num 0))) : List (word_loc α)) =
        MAP (Word : word α → word_loc α)
          (write_bytes bs (REPLICATE n (n2w 0)) (data_to_word.recordtype.config.seldef.be c)) := by replayed

/- HOL4: part_to_words c m p off = SOME (w,ws) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
  byte_aligned (i2w off) ∧ shift (dimindex (:α)) ≤ shift_length c ⇒
  build_part_words c (λi. Word (i2w (SND (lookup_mem m i)))) p (i2w off) =
  SOME (Word (i2w (SND w)),MAP (Word ∘ i2w ∘ SND) ws) -/
theorem part_to_words_IMP_build_words {α : Type} [Nonempty α] (c : config) (m : spt (Prop × Int)) (p : const_part) (off : Int) (w : Prop × Int) (ws : List (Prop × Int)) :
    part_to_words c m p off = some (w, ws) ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            byte_aligned (i2w off : word α) ∧ word_shift (dimindex α) ≤ shift_length c →
      (build_part_words c (fun i => Word (i2w (Prod.snd (lookup_mem m i)))) p (i2w off) :
          Option (word_loc α × List (word_loc α))) =
        some (Word (i2w (Prod.snd w)), MAP ((Word : word α → word_loc α) ∘ (i2w : Int → word α) ∘ Prod.snd) ws) := by replayed

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ byte_aligned (i2w off) ∧ good_dimindex (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ⇒
  i2w (make_ptr c off tag len) = i2w off ≪ (shift_length c − shift (dimindex (:α))) + 1w -/
theorem compiler_make_ptr_add {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (c : config) (off : Int) (tag : β) (len : γ) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        byte_aligned (i2w off : word α) ∧ good_dimindex α ∧ word_shift (dimindex α) ≤ shift_length c →
      (i2w (data_to_word.make_ptr c off tag len) : word α) =
        word_add (word_lsl (i2w off) (shift_length c - word_shift (dimindex α))) (n2w 1) := by replayed

/- HOL4: ∀part m off a w ws m1.
    arch_width_bits c.arch_width = dimindex (:α) ∧ byte_aligned (i2w off) ∧ byte_aligned (i2w a) ∧ good_dimindex (:α) ∧
    shift (dimindex (:α)) ≤ shift_length c ⇒
    part_to_words c m part off = SOME (w,ws) ∧
    (∀i. Word (i2w (SND (lookup_mem m1 i))) = const_word c (i2w a) (lookup_mem m i)) ⇒
    ∃v vs.
      part_to_words c m1 part (off + a) = SOME (v,vs) ∧ MAP (Word ∘ i2w ∘ SND) vs = MAP (const_word c (i2w a)) ws ∧
      Word (i2w (SND v)) = const_word c (i2w a) w -/
theorem part_to_words_add {α : Type} [Nonempty α] (c : config) (part : const_part) (m : spt (Prop × Int)) (off : Int) (a : Int) (w : Prop × Int) (ws : List (Prop × Int)) (m1 : spt (Prop × Int)) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        byte_aligned (i2w off : word α) ∧
          byte_aligned (i2w a : word α) ∧ good_dimindex α ∧ word_shift (dimindex α) ≤ shift_length c →
      (part_to_words c m part off = some (w, ws) ∧
          ∀ (i : Nat), (Word (i2w (Prod.snd (lookup_mem m1 i))) : word_loc α) = const_word c (i2w a) (lookup_mem m i)) →
        ∃ v vs,
          part_to_words c m1 part (off + a) = some (v, vs) ∧
            (MAP ((Word : word α → word_loc α) ∘ (i2w : Int → word α) ∘ Prod.snd) vs : List (word_loc α)) =
                MAP (const_word c (i2w a)) ws ∧
              (Word (i2w (Prod.snd v)) : word_loc α) = const_word c (i2w a) w := by replayed

/- HOL4: good_dimindex (:α) ⇒ byte_aligned (w * bytes_in_word) ∧ byte_aligned (bytes_in_word * w) -/
theorem byte_align_mult_bytes_in_word {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → byte_aligned (word_mul w bytes_in_word) ∧ byte_aligned (word_mul bytes_in_word w) := by replayed

/- HOL4: i2w (&(n * (dimindex (:α) DIV 8))) = bytes_in_word * n2w n -/
theorem word_bytes_i2w {α : Type} [Nonempty α] (n : Nat) :
    (i2w (int_of_num (n * (dimindex α / (8 : Nat)))) : word α) = word_mul bytes_in_word (n2w n) := by replayed

/- HOL4: ∀parts m i off a w ws m1.
    parts_to_words c m i parts off = SOME (w,ws) ∧ byte_aligned (i2w off) ∧ byte_aligned (i2w a) ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ good_dimindex (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ∧
    (∀i. Word (i2w (SND (lookup_mem m1 i))) = const_word c (i2w a) (lookup_mem m i)) ⇒
    ∃v vs.
      parts_to_words c m1 i parts (off + a) = SOME (v,vs) ∧ MAP (Word ∘ i2w ∘ SND) vs = MAP (const_word c (i2w a)) ws ∧
      Word (i2w (SND v)) = const_word c (i2w a) w -/
theorem parts_to_words_add {α : Type} [Nonempty α] (c : config) (parts : List const_part) (m : spt (Prop × Int)) (i : Nat) (off : Int) (a : Int) (w : Prop × Int) (ws : List (Prop × Int)) (m1 : spt (Prop × Int)) :
    (parts_to_words c m i parts off = some (w, ws) ∧
        byte_aligned (i2w off : word α) ∧
          byte_aligned (i2w a : word α) ∧
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
              good_dimindex α ∧
                word_shift (dimindex α) ≤ shift_length c ∧
                  ∀ (i : Nat),
                    (Word (i2w (Prod.snd (lookup_mem m1 i))) : word_loc α) = const_word c (i2w a) (lookup_mem m i)) →
      ∃ v vs,
        parts_to_words c m1 i parts (off + a) = some (v, vs) ∧
          (MAP ((Word : word α → word_loc α) ∘ (i2w : Int → word α) ∘ Prod.snd) vs : List (word_loc α)) =
              MAP (const_word c (i2w a)) ws ∧
            (Word (i2w (Prod.snd v)) : word_loc α) = const_word c (i2w a) w := by replayed

/- HOL4: ∀c m i parts off w ws.
    parts_to_words c m i parts off = SOME (w,ws) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    byte_aligned (i2w off) ∧ shift (dimindex (:α)) ≤ shift_length c ⇒
    build_words c (λi. Word (i2w (SND (lookup_mem m i)))) i parts (i2w off) =
    SOME (Word (i2w (SND w)),MAP (Word ∘ i2w ∘ SND) ws) -/
theorem parts_to_words_IMP_build_words {α : Type} [Nonempty α] (c : config) (m : spt (Prop × Int)) (i : Nat) (parts : List const_part) (off : Int) (w : Prop × Int) (ws : List (Prop × Int)) :
    parts_to_words c m i parts off = some (w, ws) ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            byte_aligned (i2w off : word α) ∧ word_shift (dimindex α) ≤ shift_length c →
      (build_words c (fun i => Word (i2w (Prod.snd (lookup_mem m i)))) i parts (i2w off) :
          Option (word_loc α × List (word_loc α))) =
        some (Word (i2w (Prod.snd w)), MAP ((Word : word α → word_loc α) ∘ (i2w : Int → word α) ∘ Prod.snd) ws) := by replayed

/- HOL4: good_dimindex (:α) ⇒ ∀m n. n ≤ m ⇒ SUC (LENGTH (n2mw n)) ≤ num_size m -/
theorem LESS_EQ_num_size {α : Type} [Nonempty α] :
    good_dimindex α → ∀ (m n : Nat), n ≤ m → Nat.succ (LENGTH (n2mw n : List (word α))) ≤ num_size m := by replayed

/- HOL4: ∀ws bs. LENGTH (write_bytes c bs ws) = LENGTH ws -/
theorem compiler_write_bytes_length (c : config) (ws : List Int) (bs : List (word (Fin 8))) :
    LENGTH (data_to_word.write_bytes c bs ws) = LENGTH ws := by
  hol4 ⟨ws bs⟩ (Induct
  \\ simp_ [data_to_word.write_bytes_def])

/- HOL4: part_to_words c m h a = SOME (w,ws) ⇒ LENGTH ws ≤ part_space_req h -/
theorem part_to_words_LENGTH (c : config) (m : spt (Prop × Int)) (h : const_part) (a : Int) (w : Prop × Int) (ws : List (Prop × Int)) :
    part_to_words c m h a = some (w, ws) → LENGTH ws ≤ part_space_req h := by replayed

/- HOL4: const_parts_to_words c parts = SOME (w,ws) ⇒ LENGTH ws ≤ SUM (MAP part_space_req parts) -/
theorem const_parts_to_words_LENGTH (c : config) (parts : List const_part) (w : Prop × Int) (ws : List (Prop × Int)) :
    const_parts_to_words c parts = some (w, ws) → LENGTH ws ≤ SUM (MAP part_space_req parts) := by replayed

/- HOL4: const_parts_to_words c parts = SOME ((y0,y1),y2) ⇒
  good_loc s (Word (i2w y1)) ∧ EVERY (good_loc s ∘ Word ∘ i2w ∘ SND) y2 -/
theorem const_parts_to_words_good_loc {α β : Type} [Nonempty α] [Nonempty β] (c : config) (parts : List const_part) (y0 : Prop) (y1 : Int) (y2 : List (Prop × Int)) (s : Nat → Prop) :
    const_parts_to_words c parts = some ((y0, y1), y2) →
      good_loc s (Word (i2w y1) : word_loc α) ∧
        EVERY ((good_loc s : word_loc β → Prop) ∘ (Word : word β → word_loc β) ∘ (i2w : Int → word β) ∘ Prod.snd) y2 := by
  hol4 ⟨⟩ (simp_ [good_loc_def, EVERY_MEM, o_DEF])

/- HOL4: do_build_const parts refs (SOME ts) = (v,refs1,SOME ts1) ∧ const_parts_to_words c parts = SOME (w,ws) ∧
  memory_rel c be ts refs sp st m dm vars ∧ SUM (MAP part_space_req parts) ≤ sp ∧
  FLOOKUP st NextFree = SOME (Word free) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧ good_dimindex (:α) ⇒
  ∃m1.
    (let
       nf = free + bytes_in_word * n2w (LENGTH ws);
       adjust = const_word c (free − curr)
     in
       memory_rel c be ts1 refs1 (sp − LENGTH ws) st⟨NextFree ↦ Word nf⟩ m1 dm ((v,adjust w)::vars) ∧
       store_list free (MAP adjust ws) m dm = SOME m1) -/
theorem memory_rel_do_build_const {α : Type} [Nonempty α] (parts : List const_part) (refs : spt (ref v)) (ts : Nat) (v : dataSem.v) (refs1 : spt (ref dataSem.v)) (ts1 : Nat) (c : config) (w : Prop × Int) (ws : List (Prop × Int)) (be : Prop) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (dataSem.v × word_loc α)) (free : word α) (curr : word α) :
    do_build_const parts refs (some ts) = (v, refs1, some ts1) ∧
        const_parts_to_words c parts = some (w, ws) ∧
          memory_rel c be ts refs sp st m dm vars ∧
            SUM (MAP part_space_req parts) ≤ sp ∧
              FLOOKUP st NextFree = some (Word free) ∧ FLOOKUP st CurrHeap = some (Word curr) ∧ good_dimindex α →
      ∃ m1,
        let nf := word_add free (word_mul bytes_in_word (n2w (LENGTH ws)));
        let adjust := const_word c (word_sub free curr);
        memory_rel c be ts1 refs1 (sp - LENGTH ws) (FUPDATE st (NextFree, Word nf)) m1 dm ((v, adjust w) :: vars) ∧
          store_list free (MAP adjust ws) m dm = some m1 := by replayed

/- HOL4: set_byte a h1 w1 be ⊕ set_byte a h2 w2 be = set_byte a (h1 ⊕ h2) (w1 ⊕ w2) be -/
theorem word_xor_set_byte {α : Type} [Nonempty α] (a : word α) (h1 : word (Fin 8)) (w1 : word α) (be : Prop) (h2 : word (Fin 8)) (w2 : word α) :
    word_xor (set_byte a h1 w1 be) (set_byte a h2 w2 be) = set_byte a (word_xor h1 h2) (word_xor w1 w2) be := by replayed

/- HOL4: ∀k vals1 vals2 res_vals a.
    xor_bytes vals1 vals2 = SOME res_vals ⇒ bytes_to_word k a vals1 0w be ⊕ bytes_to_word k a vals2 0w be = bytes_to_word k a res_vals 0w be -/
theorem xor_bytes_bytes_to_word {α : Type} [Nonempty α] (be : Prop) (k : Nat) (vals1 : List (word (Fin 8))) (vals2 : List (word (Fin 8))) (res_vals : List (word (Fin 8))) (a : word α) :
    xor_bytes vals1 vals2 = some res_vals →
      word_xor (bytes_to_word k a vals1 (n2w 0) be) (bytes_to_word k a vals2 (n2w 0) be) =
        bytes_to_word k a res_vals (n2w 0) be := by
  hol4 ⟨k vals1 vals2 res_vals a⟩ (Induct
  \\ gvs []
  \\ once_rewrite_tac [bytes_to_word_def]
  \\ simp_ []
  \\ Cases
  \\ Cases_on vals2
  \\ simp_ [semanticPrimitives.xor_bytes_def]
  \\ simp_ [AllCaseEqs, PULL_EXISTS]
  \\ rpt strip_tac
  \\ last_x_assum drule
  \\ disch_then (gsym rewrite_with)
  \\ gvs [word_xor_set_byte])

/- HOL4: ∀xs ys zs. xor_bytes xs ys = SOME zs ⇒ LENGTH xs ≤ LENGTH zs ∧ LENGTH zs = LENGTH ys -/
theorem xor_bytes_length (xs : List (word (Fin 8))) (ys : List (word (Fin 8))) (zs : List (word (Fin 8))) :
    xor_bytes xs ys = some zs → LENGTH xs ≤ LENGTH zs ∧ LENGTH zs = LENGTH ys := by
  hol4 ⟨xs ys zs⟩ (Induct
  \\ Cases_on ys
  \\ gvs [semanticPrimitives.xor_bytes_def, AllCaseEqs]
  \\ rw_ []
  \\ gvs [])

/- HOL4: ∀n xs ys zs. xor_bytes xs ys = SOME zs ⇒ xor_bytes (DROP n xs) (DROP n ys) = SOME (DROP n zs) -/
theorem xor_bytes_drop (n : Nat) (xs : List (word (Fin 8))) (ys : List (word (Fin 8))) (zs : List (word (Fin 8))) :
    xor_bytes xs ys = some zs → xor_bytes (DROP n xs) (DROP n ys) = some (DROP n zs) := by
  hol4 ⟨n xs ys zs⟩ (Induct_on xs
  \\ Cases_on ys
  \\ gvs [semanticPrimitives.xor_bytes_def]
  \\ Cases_on n
  \\ gvs []
  \\ gvs []
  \\ gvs [semanticPrimitives.xor_bytes_def, AllCaseEqs]
  \\ rw_ []
  \\ gvs [])

/- HOL4: ∀zs1 zs2 vals1 vals2 res_vals.
    xor_bytes vals1 vals2 = SOME res_vals ∧ good_dimindex (:α) ∧ EVERY (λw. w = 0w) zs1 ∧ EVERY (λw. w = 0w) zs2 ∧
    LENGTH zs1 = LENGTH vals1 DIV (dimindex (:α) DIV 8) + 1 ∧ LENGTH zs2 = LENGTH vals2 DIV (dimindex (:α) DIV 8) + 1 ⇒
    xor_words (write_bytes vals1 zs1 be) (write_bytes vals2 zs2 be) = SOME (write_bytes res_vals zs2 be) -/
theorem xor_bytes_xor_words {α : Type} [Nonempty α] (be : Prop) (zs1 : List (word α)) (zs2 : List (word α)) (vals1 : List (word (Fin 8))) (vals2 : List (word (Fin 8))) (res_vals : List (word (Fin 8))) :
    xor_bytes vals1 vals2 = some res_vals ∧
        good_dimindex α ∧
          EVERY (fun w => w = n2w 0) zs1 ∧
            EVERY (fun w => w = n2w 0) zs2 ∧
              LENGTH zs1 = LENGTH vals1 / (dimindex α / 8) + 1 ∧ LENGTH zs2 = LENGTH vals2 / (dimindex α / 8) + 1 →
      xor_words (write_bytes vals1 zs1 be) (write_bytes vals2 zs2 be) = some (write_bytes res_vals zs2 be) := by
  rintro ⟨h, hd, hz1, hz2, h1, h2⟩
  unfold LENGTH at h1 h2
  apply Aux.M18PartG.xor_write be h hz1 hz2
  · have hp : 0 < dimindex α / 8 := by unfold good_dimindex at hd; omega
    rw [h1, Nat.mul_succ]
    have := Nat.div_add_mod vals1.length (dimindex α / 8)
    have := Nat.mod_lt vals1.length hp
    omega
  · rw [h1, h2]
    exact Nat.succ_le_succ (Nat.div_le_div_right (Aux.M18PartG.xor_length_le h))

/- HOL4: xor_bytes vals1 vals2 = SOME res_vals ∧ good_dimindex (:α) ⇒
  xor_words (write_bytes vals1 (make_zeros vals1) be) (write_bytes vals2 (make_zeros vals2) be) =
  SOME (write_bytes res_vals (make_zeros vals2) be) -/
theorem xor_bytes_xor_words_2 {α : Type} [Nonempty α] (vals1 : List (word (Fin 8))) (vals2 : List (word (Fin 8))) (res_vals : List (word (Fin 8))) (be : Prop) :
    xor_bytes vals1 vals2 = some res_vals ∧ good_dimindex α →
      (xor_words (write_bytes vals1 (make_zeros vals1) be) (write_bytes vals2 (make_zeros vals2) be) :
          Option (List (word α))) =
        some (write_bytes res_vals (make_zeros vals2) be) := by replayed

/- HOL4: ∀vals1 vals2 res_vals a1 a2 be frame m.
    xor_words vals1 vals2 = SOME res_vals ∧ good_dimindex (:α) ∧ LENGTH vals1 < dimword (:α) ∧
    (word_list a1 (MAP Word vals1) * word_list a2 (MAP Word vals2) * frame) (fun2set (m,dm)) ⇒
    ∃m1.
      (word_list a1 (MAP Word vals1) * word_list a2 (MAP Word res_vals) * frame) (fun2set (m1,dm)) ∧
      word_xor_bytes a1 a2 (n2w (LENGTH vals1)) dm m = SOME m1 -/
theorem xor_words_word_list {α β : Type} [Nonempty α] [Nonempty β] (dm : word α → Prop) (vals1 : List (word α)) (vals2 : List (word α)) (res_vals : List (word α)) (a1 : word α) (a2 : word α) (be : β) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) :
    xor_words vals1 vals2 = some res_vals ∧
        good_dimindex α ∧
          LENGTH vals1 < dimword α ∧
            STAR (STAR (word_list a1 (MAP Word vals1)) (word_list a2 (MAP Word vals2))) frame (fun2set (m, dm)) →
      ∃ m1,
        STAR (STAR (word_list a1 (MAP Word vals1)) (word_list a2 (MAP Word res_vals))) frame (fun2set (m1, dm)) ∧
          word_xor_bytes a1 a2 (n2w (LENGTH vals1)) dm m = some m1 := by replayed

/- HOL4: ∀vals1 res_vals a1 be frame m.
    xor_words vals1 vals1 = SOME res_vals ∧ good_dimindex (:α) ∧ LENGTH vals1 < dimword (:α) ∧
    (word_list a1 (MAP Word vals1) * frame) (fun2set (m,dm)) ⇒
    ∃m1.
      (word_list a1 (MAP Word res_vals) * frame) (fun2set (m1,dm)) ∧
      word_xor_bytes a1 a1 (n2w (LENGTH vals1)) dm m = SOME m1 -/
theorem xor_words_word_list_alias {α β : Type} [Nonempty α] [Nonempty β] (dm : word α → Prop) (vals1 : List (word α)) (res_vals : List (word α)) (a1 : word α) (be : β) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) :
    xor_words vals1 vals1 = some res_vals ∧
        good_dimindex α ∧ LENGTH vals1 < dimword α ∧ STAR (word_list a1 (MAP Word vals1)) frame (fun2set (m, dm)) →
      ∃ m1,
        STAR (word_list a1 (MAP Word res_vals)) frame (fun2set (m1, dm)) ∧
          word_xor_bytes a1 a1 (n2w (LENGTH vals1)) dm m = some m1 := by replayed

/- HOL4: ∀a1 a2 be frame.
    xor_bytes vals1 vals2 = SOME res_vals ∧ good_dimindex (:α) ∧ LENGTH (make_zeros vals1) < dimword (:α) ∧
    (word_list a1 (MAP Word (write_bytes vals1 (make_zeros vals1) be)) *
     word_list a2 (MAP Word (write_bytes vals2 (make_zeros vals2) be)) * frame) (fun2set (m,dm)) ⇒
    ∃m1.
      (word_list a1 (MAP Word (write_bytes vals1 (make_zeros vals1) be)) *
       word_list a2 (MAP Word (write_bytes res_vals (make_zeros vals2) be)) * frame) (fun2set (m1,dm)) ∧
      word_xor_bytes a1 a2 (n2w (LENGTH (make_zeros vals1))) dm m = SOME m1 -/
theorem xor_bytes_word_list {α : Type} [Nonempty α] (vals1 : List (word (Fin 8))) (vals2 : List (word (Fin 8))) (res_vals : List (word (Fin 8))) (m : word α → word_loc α) (dm : word α → Prop) (a1 : word α) (a2 : word α) (be : Prop) (frame : (word α × word_loc α → Prop) → Prop) :
    xor_bytes vals1 vals2 = some res_vals ∧
        good_dimindex α ∧
          LENGTH (make_zeros vals1 : List (word α)) < dimword α ∧
            STAR
              (STAR (word_list a1 (MAP (Word : word α → word_loc α) (write_bytes vals1 (make_zeros vals1) be)))
                (word_list a2 (MAP (Word : word α → word_loc α) (write_bytes vals2 (make_zeros vals2) be))))
              frame (fun2set (m, dm)) →
      ∃ m1,
        STAR
            (STAR (word_list a1 (MAP (Word : word α → word_loc α) (write_bytes vals1 (make_zeros vals1) be)))
              (word_list a2 (MAP (Word : word α → word_loc α) (write_bytes res_vals (make_zeros vals2) be))))
            frame (fun2set (m1, dm)) ∧
          word_xor_bytes a1 a2 (n2w (LENGTH (make_zeros vals1 : List (word α)))) dm m = some m1 := by replayed

/- HOL4: ∀a1 be frame.
    xor_bytes vals1 vals1 = SOME res_vals1 ∧ good_dimindex (:α) ∧ LENGTH (make_zeros vals1) < dimword (:α) ∧
    (word_list a1 (MAP Word (write_bytes vals1 (make_zeros vals1) be)) * frame) (fun2set (m,dm)) ⇒
    ∃m1.
      (word_list a1 (MAP Word (write_bytes res_vals1 (make_zeros vals1) be)) * frame) (fun2set (m1,dm)) ∧
      word_xor_bytes a1 a1 (n2w (LENGTH (make_zeros vals1))) dm m = SOME m1 -/
theorem xor_bytes_word_list_alias {α : Type} [Nonempty α] (vals1 : List (word (Fin 8))) (res_vals1 : List (word (Fin 8))) (m : word α → word_loc α) (dm : word α → Prop) (a1 : word α) (be : Prop) (frame : (word α × word_loc α → Prop) → Prop) :
    xor_bytes vals1 vals1 = some res_vals1 ∧
        good_dimindex α ∧
          LENGTH (make_zeros vals1 : List (word α)) < dimword α ∧
            STAR (word_list a1 (MAP (Word : word α → word_loc α) (write_bytes vals1 (make_zeros vals1) be))) frame
              (fun2set (m, dm)) →
      ∃ m1,
        STAR (word_list a1 (MAP (Word : word α → word_loc α) (write_bytes res_vals1 (make_zeros vals1) be))) frame
            (fun2set (m1, dm)) ∧
          word_xor_bytes a1 a1 (n2w (LENGTH (make_zeros vals1 : List (word α)))) dm m = some m1 := by replayed

/- HOL4: el_length (Bytes be fl vals zeros) = LENGTH zeros + 1 -/
theorem el_length_Bytes {α : Type} [Nonempty α] (be : Prop) (fl : Prop) (vals : List (word (Fin 8))) (zeros : List (word α)) :
    el_length (Bytes be fl vals zeros) = LENGTH zeros + 1 := by
  hol4 ⟨⟩ (gvs [el_length_def, Bytes_def])

/- HOL4: blocks_unique ts (all_vs refs (RefPtr bl1 p1::RefPtr bl2 p2::MAP FST vars)) ⇒
  blocks_unique ts (all_vs (insert p2 (ByteArray fl2 res_vals) refs) (RefPtr bl1 p1::RefPtr bl2 p2::MAP FST vars)) -/
theorem blocks_unique_insert_ByteArray2 {α : Type} [Nonempty α] (ts : Nat) (refs : spt (ref v)) (bl1 : Prop) (p1 : Nat) (bl2 : Prop) (p2 : Nat) (vars : List (v × α)) (fl2 : Prop) (res_vals : List (word (Fin 8))) :
    blocks_unique ts (all_vs refs (v.RefPtr bl1 p1 :: v.RefPtr bl2 p2 :: MAP Prod.fst vars)) →
      blocks_unique ts
        (all_vs (sptree.insert p2 (bvlSem.ByteArray fl2 res_vals) refs)
          (v.RefPtr bl1 p1 :: v.RefPtr bl2 p2 :: MAP Prod.fst vars)) := by
  hol4 ⟨⟩ (simp_ [blocks_unique_def]
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ gvs []
  \\ gvs [all_vs_def]
  \\ rw_ []
  \\ gvs [v_all_vs_def, v_all_vs_append, lookup_insert, AllCaseEqs]
  \\ metis_tac [])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
  lookup p1 refs = SOME (ByteArray fl1 vals1) ∧ lookup p2 refs = SOME (ByteArray fl2 vals2) ∧
  xor_bytes vals1 vals2 = SOME res_vals ∧ good_dimindex (:α) ⇒
  ∃w1 a1 w2 a2 x1 m1.
    v1 = Word w1 ∧ v2 = Word w2 ∧ get_real_addr c st w1 = SOME a1 ∧ get_real_addr c st w2 = SOME a2 ∧ m a1 = Word x1 ∧
    a1 ∈ dm ∧ word_xor_bytes (a1 + bytes_in_word) (a2 + bytes_in_word) (decode_length c x1) dm m = SOME m1 ∧
    memory_rel c be ts (insert p2 (ByteArray fl2 res_vals) refs) sp st m1 dm
      ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) -/
theorem memory_rel_xor_bytes {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl1 : Prop) (p1 : Nat) (v1 : word_loc α) (bl2 : Prop) (p2 : Nat) (v2 : word_loc α) (vars : List (v × word_loc α)) (fl1 : Prop) (vals1 : List (word (Fin 8))) (fl2 : Prop) (vals2 : List (word (Fin 8))) (res_vals : List (word (Fin 8))) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray fl1 vals1) ∧
          lookup p2 refs = some (bvlSem.ByteArray fl2 vals2) ∧ xor_bytes vals1 vals2 = some res_vals ∧ good_dimindex α →
      ∃ w1 a1 w2 a2 x1 m1,
        v1 = Word w1 ∧
          v2 = Word w2 ∧
            get_real_addr c st w1 = some a1 ∧
              get_real_addr c st w2 = some a2 ∧
                m a1 = Word x1 ∧
                  IN a1 dm ∧
                    word_xor_bytes (word_add a1 bytes_in_word) (word_add a2 bytes_in_word) (decode_length c x1) dm m =
                        some m1 ∧
                      memory_rel c be ts (sptree.insert p2 (bvlSem.ByteArray fl2 res_vals) refs) sp st m1 dm
                        ((v.RefPtr bl1 p1, v1) :: (v.RefPtr bl2 p2, v2) :: vars) := by replayed

/- HOL4: good_dimindex (:α) ∧ byte_aligned a ∧ i < dimindex (:α) DIV 8 ⇒ byte_align (a + n2w i) = a -/
theorem byte_align_add_byte {α : Type} [Nonempty α] (a : word α) (i : Nat) :
    good_dimindex α ∧ byte_aligned a ∧ i < dimindex α / 8 → byte_align (word_add a (n2w i)) = a := by replayed

/- HOL4: ∀a i.
    good_dimindex (:α) ∧ byte_aligned a ⇒
    byte_align (a + n2w i) = a + n2w (i DIV (dimindex (:α) DIV 8) * (dimindex (:α) DIV 8)) -/
theorem byte_align_add_offset {α : Type} [Nonempty α] (a : word α) (i : Nat) :
    good_dimindex α ∧ byte_aligned a →
      byte_align (word_add a (n2w i)) = word_add a (n2w (i / (dimindex α / 8) * (dimindex α / 8))) := by replayed

/- HOL4: ∀a b m dm be v old.
    good_dimindex (:α) ∧ byte_aligned a ∧ byte_aligned b ∧ a ≠ b ∧ a ∈ dm ∧ b ∈ dm ∧ m a = Word v ∧ m b = Word old ⇒
    word_copy_fwd be (n2w (dimindex (:α) DIV 8)) a b m dm = SOME m⦇b ↦ Word v⦈ -/
theorem word_copy_fwd_word {α : Type} [Nonempty α] (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (v : word α) (old : word α) :
    good_dimindex α ∧ byte_aligned a ∧ byte_aligned b ∧ ¬a = b ∧ IN a dm ∧ IN b dm ∧ m a = Word v ∧ m b = Word old →
      word_copy_fwd be (n2w (dimindex α / 8)) a b m dm = some (UPDATE b (Word v) m) := by replayed

/- HOL4: OPTION_BIND (OPTION_BIND value step) next = OPTION_BIND value (λx. OPTION_BIND (step x) next) -/
theorem copy_OPTION_BIND_assoc {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (value : Option γ) (step : γ → Option β) (next : β → Option α) :
    OPTION_BIND (OPTION_BIND value step) next = OPTION_BIND value fun x => OPTION_BIND (step x) next := by
  hol4 ⟨⟩ (Cases_on value
  \\ simp_ [])

/- HOL4: ∀n rest a b m dm be.
    good_dimindex (:α) ∧ n MOD 4 = 0 ∧ n + rest < dimword (:α) ⇒
    word_copy_fwd be (n2w (n + rest)) a b m dm =
    OPTION_BIND (word_copy_fwd be (n2w n) a b m dm) (λm'. word_copy_fwd be (n2w rest) (a + n2w n) (b + n2w n) m' dm) -/
theorem word_copy_fwd_add {α : Type} [Nonempty α] (n : Nat) (rest : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) :
    good_dimindex α ∧ n % 4 = 0 ∧ n + rest < dimword α →
      word_copy_fwd be (n2w (n + rest)) a b m dm =
        OPTION_BIND (word_copy_fwd be (n2w n) a b m dm) fun m' =>
          word_copy_fwd be (n2w rest) (word_add a (n2w n)) (word_add b (n2w n)) m' dm := by replayed

/- HOL4: ∀n a b m dm be v old.
    good_dimindex (:α) ∧ byte_aligned a ∧ byte_aligned b ∧ a ≠ b ∧ a ∈ dm ∧ b ∈ dm ∧ m a = Word v ∧ m b = Word old ∧
    dimindex (:α) DIV 8 ≤ n ∧ n < dimword (:α) ⇒
    word_copy_fwd be (n2w n) a b m dm =
    word_copy_fwd be (n2w (n − dimindex (:α) DIV 8)) (a + bytes_in_word) (b + bytes_in_word) m⦇b ↦ Word v⦈ dm -/
theorem word_copy_fwd_step_word {α : Type} [Nonempty α] (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (v : word α) (old : word α) :
    good_dimindex α ∧
        byte_aligned a ∧
          byte_aligned b ∧
            ¬a = b ∧ IN a dm ∧ IN b dm ∧ m a = Word v ∧ m b = Word old ∧ dimindex α / 8 ≤ n ∧ n < dimword α →
      word_copy_fwd be (n2w n) a b m dm =
        word_copy_fwd be (n2w (n - dimindex α / 8)) (word_add a bytes_in_word) (word_add b bytes_in_word)
          (UPDATE b (Word v) m) dm := by replayed

/- HOL4: ∀k a b m dm be w1 w2 w3 old1 old2 old3.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ byte_aligned a ∧ byte_aligned b ∧
    ALL_DISTINCT [a; a + n2w k; a + n2w (2 * k); b; b + n2w k; b + n2w (2 * k)] ∧
    EVERY (λp. p ∈ dm) [a; a + n2w k; a + n2w (2 * k); b; b + n2w k; b + n2w (2 * k)] ∧ m a = Word w1 ∧
    m (a + n2w k) = Word w2 ∧ m (a + n2w (2 * k)) = Word w3 ∧ m b = Word old1 ∧ m (b + n2w k) = Word old2 ∧
    m (b + n2w (2 * k)) = Word old3 ⇒
    word_copy_fwd be (n2w (3 * k)) a b m dm = SOME m⦇b + n2w (2 * k) ↦ Word w3; b + n2w k ↦ Word w2; b ↦ Word w1⦈ -/
theorem word_copy_fwd_three_words {α : Type} [Nonempty α] (k : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (w1 : word α) (w2 : word α) (w3 : word α) (old1 : word α) (old2 : word α) (old3 : word α) :
    good_dimindex α ∧
        k = dimindex α / 8 ∧
          byte_aligned a ∧
            byte_aligned b ∧
              ALL_DISTINCT
                  [a, word_add a (n2w k), word_add a (n2w (2 * k)), b, word_add b (n2w k), word_add b (n2w (2 * k))] ∧
                EVERY (fun p => IN p dm)
                    [a, word_add a (n2w k), word_add a (n2w (2 * k)), b, word_add b (n2w k), word_add b (n2w (2 * k))] ∧
                  m a = Word w1 ∧
                    m (word_add a (n2w k)) = Word w2 ∧
                      m (word_add a (n2w (2 * k))) = Word w3 ∧
                        m b = Word old1 ∧ m (word_add b (n2w k)) = Word old2 ∧ m (word_add b (n2w (2 * k))) = Word old3 →
      word_copy_fwd be (n2w (3 * k)) a b m dm =
        some (UPDATE (word_add b (n2w (2 * k))) (Word w3) (UPDATE (word_add b (n2w k)) (Word w2) (UPDATE b (Word w1) m))) := by replayed

/- HOL4: ∀k d a b m dm be w1 w2 w3 old0 old1 old2 old3 hi.
    good_dimindex (:α) ∧ k = dimindex (:α) DIV 8 ∧ 0 < d ∧ d < k ∧ byte_aligned a ∧ byte_aligned b ∧
    ALL_DISTINCT [a; a + n2w k; a + n2w (2 * k); b; b + n2w k; b + n2w (2 * k); b + n2w (3 * k)] ∧
    EVERY (λp. p ∈ dm) [a; a + n2w k; a + n2w (2 * k); b; b + n2w k; b + n2w (2 * k); b + n2w (3 * k)] ∧ m a = Word w1 ∧
    m (a + n2w k) = Word w2 ∧ m (a + n2w (2 * k)) = Word w3 ∧ m b = Word old0 ∧ m (b + n2w k) = Word old1 ∧
    m (b + n2w (2 * k)) = Word old2 ∧ m (b + n2w (3 * k)) = Word old3 ⇒
    (let
       push w = if be then w ⋙ (8 * d) else w ≪ (8 * d);
       pull w = if be then w ≪ (8 * (k − d)) else w ⋙ (8 * (k − d))
     in
       word_copy_fwd be (n2w (3 * k)) a (b + n2w d) m⦇b ↦ Word (pull hi ‖ old0 && push (-1w))⦈ dm =
       SOME
         m⦇
           b + n2w (3 * k) ↦ Word (pull w3 ‖ old3 && push (-1w)); b + n2w (2 * k) ↦ Word (pull w2 ‖ push w3);
           b + n2w k ↦ Word (pull w1 ‖ push w2); b ↦ Word (pull hi ‖ push w1)
         ⦈) -/
theorem word_copy_fwd_shift_three_words {α : Type} [Nonempty α] (k : Nat) (d : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (w1 : word α) (w2 : word α) (w3 : word α) (old0 : word α) (old1 : word α) (old2 : word α) (old3 : word α) (hi : word α) :
    good_dimindex α ∧
        k = dimindex α / 8 ∧
          0 < d ∧
            d < k ∧
              byte_aligned a ∧
                byte_aligned b ∧
                  ALL_DISTINCT
                      [a, word_add a (n2w k), word_add a (n2w (2 * k)), b, word_add b (n2w k), word_add b (n2w (2 * k)),
                        word_add b (n2w (3 * k))] ∧
                    EVERY (fun p => IN p dm)
                        [a, word_add a (n2w k), word_add a (n2w (2 * k)), b, word_add b (n2w k), word_add b (n2w (2 * k)),
                          word_add b (n2w (3 * k))] ∧
                      m a = Word w1 ∧
                        m (word_add a (n2w k)) = Word w2 ∧
                          m (word_add a (n2w (2 * k))) = Word w3 ∧
                            m b = Word old0 ∧
                              m (word_add b (n2w k)) = Word old1 ∧
                                m (word_add b (n2w (2 * k))) = Word old2 ∧ m (word_add b (n2w (3 * k))) = Word old3 →
      let push := fun w => if be then word_lsr w (8 * d) else word_lsl w (8 * d);
      let pull := fun w => if be then word_lsl w (8 * (k - d)) else word_lsr w (8 * (k - d));
      word_copy_fwd be (n2w (3 * k)) a (word_add b (n2w d))
          (UPDATE b (Word (word_or (pull hi) (word_and old0 (push (word_2comp (n2w 1)))))) m) dm =
        some
          (UPDATE (word_add b (n2w (3 * k))) (Word (word_or (pull w3) (word_and old3 (push (word_2comp (n2w 1))))))
            (UPDATE (word_add b (n2w (2 * k))) (Word (word_or (pull w2) (push w3)))
              (UPDATE (word_add b (n2w k)) (Word (word_or (pull w1) (push w2)))
                (UPDATE b (Word (word_or (pull hi) (push w1))) m)))) := by replayed

/- HOL4: byte_copy_memory_rel k blocks b m m -/
theorem byte_copy_memory_rel_refl {α β : Type} [Nonempty α] [Nonempty β] (k : Nat) (blocks : Nat) (b : word α) (m : word α → β) :
    byte_copy_memory_rel k blocks b m m := by
  hol4 ⟨⟩ (simp_ [byte_copy_memory_rel_def])

/- HOL4: byte_copy_memory_rel k 0 b actual model ⇔ actual = model -/
theorem byte_copy_memory_rel_zero {α β : Type} [Nonempty α] [Nonempty β] (k : Nat) (b : word α) (actual : word α → β) (model : word α → β) :
    byte_copy_memory_rel k 0 b actual model = (actual = model) := by
  hol4 ⟨⟩ (simp_ [byte_copy_memory_rel_def, FUN_EQ_THM])

/- HOL4: byte_copy_memory_rel k (SUC blocks) b actual model ⇒
  byte_copy_memory_rel k blocks (b + n2w (3 * k)) actual⦇b + n2w (2 * k) ↦ v2; b + n2w k ↦ v1; b ↦ v0⦈
    model⦇b + n2w (2 * k) ↦ v2; b + n2w k ↦ v1; b ↦ v0⦈ -/
theorem byte_copy_memory_rel_step {α β : Type} [Nonempty α] [Nonempty β] (k : Nat) (blocks : Nat) (b : word α) (actual : word α → β) (model : word α → β) (v2 : β) (v1 : β) (v0 : β) :
    byte_copy_memory_rel k (Nat.succ blocks) b actual model →
      byte_copy_memory_rel k blocks (word_add b (n2w (3 * k)))
        (UPDATE (word_add b (n2w (2 * k))) v2 (UPDATE (word_add b (n2w k)) v1 (UPDATE b v0 actual)))
        (UPDATE (word_add b (n2w (2 * k))) v2 (UPDATE (word_add b (n2w k)) v1 (UPDATE b v0 model))) := by replayed

/- HOL4: ∀a b m dm be value updated.
    good_dimindex (:α) ∧ a ≠ b ∧ mem_store_byte_aux m dm be b value = SOME updated ⇒
    mem_load_byte_aux updated dm be a = mem_load_byte_aux m dm be a -/
theorem mem_load_byte_aux_store_other {α : Type} [Nonempty α] (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (value : word (Fin 8)) (updated : word α → word_loc α) :
    good_dimindex α ∧ ¬a = b ∧ mem_store_byte_aux m dm be b value = some updated →
      mem_load_byte_aux updated dm be a = mem_load_byte_aux m dm be a := by
  hol4 ⟨a b m dm be value updated⟩ (rpt gen_tac
  \\ strip_tac
  \\ namedCases_on (m (byte_align b)) ["old_word", "label1 label2"]
  \\ gvs [wordSem.mem_store_byte_aux_def, AllCaseEqs]
  \\ Cases_on (byte_align a = byte_align b)
  \\ gvs [wordSem.mem_load_byte_aux_def, APPLY_UPDATE_THM, misc.get_byte_set_byte_diff])

/- HOL4: good_dimindex (:α) ∧ mem_store_byte_aux m dm be a value = SOME updated ⇒
  mem_load_byte_aux updated dm be a = SOME value -/
theorem mem_load_byte_aux_store_same {α : Type} [Nonempty α] (m : word α → word_loc α) (dm : word α → Prop) (be : Prop) (a : word α) (value : word (Fin 8)) (updated : word α → word_loc α) :
    good_dimindex α ∧ mem_store_byte_aux m dm be a value = some updated → mem_load_byte_aux updated dm be a = some value := by
  hol4 ⟨⟩ (strip_tac
  \\ namedCases_on (m (byte_align a)) ["old_word", "label1 label2"]
  \\ gvs [wordSem.mem_store_byte_aux_def, wordSem.mem_load_byte_aux_def, APPLY_UPDATE_THM, AllCaseEqs, misc.good_dimindex_get_byte_set_byte])

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr flag p,Word w)::vars) ∧ lookup p refs = SOME (ByteArray array_flag xs) ∧
  good_dimindex (:α) ∧ get_real_addr c st w = SOME a ⇒
  ∀i. i < LENGTH xs ⇒ mem_load_byte_aux m dm be (a + bytes_in_word + n2w i) = SOME xs❲i❳ -/
theorem memory_rel_ByteArray_loads {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (flag : Prop) (p : Nat) (w : word α) (vars : List (v × word_loc α)) (array_flag : Prop) (xs : List (word (Fin 8))) (a : word α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr flag p, Word w) :: vars) ∧
        lookup p refs = some (bvlSem.ByteArray array_flag xs) ∧ good_dimindex α ∧ get_real_addr c st w = some a →
      ∀ (i : Nat),
        i < LENGTH xs → mem_load_byte_aux m dm be (word_add (word_add a bytes_in_word) (n2w i)) = some (EL i xs) := by
  hol4 ⟨⟩ (strip_tac
  \\ (drule_all memory_rel_ByteArray_IMP \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ n < dimword (:α) DIV 8 ∧ good_dimindex (:α) ∧ MEM (Number (&n),value) vars ⇒
  value = Word (n2w (2 * n)) -/
theorem memory_rel_get_small_num {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (n : Nat) (value : word_loc α) :
    memory_rel c be ts refs sp st m dm vars ∧
        n < dimword α / 8 ∧ good_dimindex α ∧ MEM (v.Number (int_of_num n), value) vars →
      value = Word (n2w (2 * n)) := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr flag1 p1,Word w1)::(RefPtr flag2 p2,Word w2)::vars) ∧
  lookup p1 refs = SOME (ByteArray array_flag1 xs) ∧ lookup p2 refs = SOME (ByteArray array_flag2 ys) ∧
  good_dimindex (:α) ∧ p1 ≠ p2 ∧ get_real_addr c st w1 = SOME a ∧ get_real_addr c st w2 = SOME b ⇒
  ∀i j. i < LENGTH xs ∧ j < LENGTH ys ⇒ a + bytes_in_word + n2w i ≠ b + bytes_in_word + n2w j -/
theorem memory_rel_byte_arrays_disjoint {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (flag1 : Prop) (p1 : Nat) (w1 : word α) (flag2 : Prop) (p2 : Nat) (w2 : word α) (vars : List (v × word_loc α)) (array_flag1 : Prop) (xs : List (word (Fin 8))) (array_flag2 : Prop) (ys : List (word (Fin 8))) (a : word α) (b : word α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr flag1 p1, Word w1) :: (v.RefPtr flag2 p2, Word w2) :: vars) ∧
        lookup p1 refs = some (bvlSem.ByteArray array_flag1 xs) ∧
          lookup p2 refs = some (bvlSem.ByteArray array_flag2 ys) ∧
            good_dimindex α ∧ ¬p1 = p2 ∧ get_real_addr c st w1 = some a ∧ get_real_addr c st w2 = some b →
      ∀ (i j : Nat),
        i < LENGTH xs ∧ j < LENGTH ys →
          ¬word_add (word_add a bytes_in_word) (n2w i) = word_add (word_add b bytes_in_word) (n2w j) := by replayed

/- HOL4: ∀len base m dm model.
    store_list base (REPLICATE len value) m dm = SOME model ⇒
    ∀p. model p = if ∃i. i < len ∧ p = base + n2w i * bytes_in_word then value else m p -/
theorem store_list_replicate_memory {α : Type} [Nonempty α] (value : word_loc α) (len : Nat) (base : word α) (m : word α → word_loc α) (dm : word α → Prop) (model : word α → word_loc α) :
    store_list base (REPLICATE len value) m dm = some model →
      ∀ (p : word α), model p = if ∃ i, i < len ∧ p = word_add base (word_mul (n2w i) bytes_in_word) then value else m p := by replayed

/- HOL4: memory_rel c be ts refs sp st m dm vars ∧ good_dimindex (:α) ∧ 0 < sp ∧ FLOOKUP st NextFree = SOME (Word next_free) ∧
  FLOOKUP st CurrHeap = SOME (Word curr) ∧ make_ptr c (next_free − curr) 0w len = Word ptr ⇒
  get_real_addr c st ptr = SOME next_free ∧ byte_aligned next_free -/
theorem memory_rel_next_free_addr {α β : Type} [Nonempty α] [Nonempty β] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) (next_free : word α) (curr : word α) (len : Nat) (ptr : word α) :
    memory_rel c be ts refs sp st m dm vars ∧
        good_dimindex α ∧
          0 < sp ∧
            FLOOKUP st NextFree = some (Word next_free) ∧
              FLOOKUP st CurrHeap = some (Word curr) ∧
                make_ptr c (word_sub next_free curr) (n2w 0 : word β) len = Word ptr →
      get_real_addr c st ptr = some next_free ∧ byte_aligned next_free := by replayed

end data_to_word_memoryProof
