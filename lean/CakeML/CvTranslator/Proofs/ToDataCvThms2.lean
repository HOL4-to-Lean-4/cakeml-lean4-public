import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.BviLet
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.BvlConst
import CakeML.Compiler.Backend.BvlHandle
import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.BvlJump
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.ClosFvs
import CakeML.Compiler.Backend.ClosInterp
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosLetop
import CakeML.Compiler.Backend.ClosMti
import CakeML.Compiler.Backend.ClosNumber
import CakeML.Compiler.Backend.ClosOp
import CakeML.Compiler.Backend.ClosTicks
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DataLive
import CakeML.Compiler.Backend.DataSimp
import CakeML.Compiler.Backend.DataSpace
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.FlatTicks
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.JsonLang
import CakeML.Compiler.Backend.PatternMatching.PatternCommon
import CakeML.Compiler.Backend.PatternMatching.PatternComp
import CakeML.Compiler.Backend.PatternMatching.PatternExh
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.SourceDce
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.SourceLet
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.SourceToSource
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.CvStd
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.CvTranslator.Generated.CvStd
import CakeML.CvTranslator.Generated.Decoders
import CakeML.CvTranslator.Generated.ToDataCv1
import CakeML.CvTranslator.Generated.ToDataCv2
import CakeML.CvTranslator.Generated.ToDataCv3
import CakeML.CvTranslator.Generated.ToDataCv4
import CakeML.CvTranslator.Generated.ToDataCv5
import CakeML.CvTranslator.ToDataCv
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.SptClosure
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
import CakeML.Semantics.FpSem
import CakeML.Semantics.Namespace
import CakeML.Replay.OldNames
import CakeML.CvTranslator.Generated.BackendX64EvalCv
import CakeML.Replay.ToDataCvProofs13
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with cv_trans. The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace to_data_cv
open HOL
open asm (addr binop cmp fp inst memop reg_imm)
open ast (ast_t dec div_round lit_size lop opb prim_type shift test thunk_mode thunk_op word_size)
open backend (to_bvi to_bvl to_clos to_data to_flat)
open backend_common (Metadata None Stub add_annotation add_metadata annotation bind_tag bool_to_tag bvl_num_stubs bvl_to_bvi_namespaces chr_tag clos_tag_shift closure_tag data_num_stubs div_tag empty_metadata false_tag is_exn_tag list_delete metadata mk_cons nil_tag opw orphan_trace partial_app_tag runtime_ctor_tag runtime_exn_tag small_enough_int smallnum_op stack_num_stubs subscript_tag tra true_tag tuple_tag word_num_stubs)
open backend_passes (any_prog to_bvi_all to_bvl_all to_clos_all to_data_all to_flat_all)
open basis_cv (from_misc_misc_app_list from_mlsexp_mlsexp_str_tree from_mlstring_fmap from_mlstring_mlstring_mlstring)
open bvi_inline (bvi_mk_tick canonical_wrapper inline_all inline_exp inline_exps wrapper_ok)
open bvi_tailrec (LAST1 apply_op arg_ty args_from assoc_op check_exp check_op decide_ty dummy from_op get_bin_args has_rec_list has_rec_sing id_from_op index_of is_arith is_const is_rec is_rel let_wrap op_eq op_type opbinargs push_call rewrite scan_expr_list scan_expr_sing term_ok term_ok_any term_ok_int to_op try_swap try_update update_context v_ty)
open bvi_tmc (bind bvi_to_cb bvi_to_cb_aux bvi_to_cb_aux_sing call_block call_to_cb cb_to_bvi_worker cb_to_bvi_worker_aux cb_to_bvi_worker_aux_alt cb_to_bvi_wrapper fill_hole finalise_cons find_call float_call mut_cons optimise_call pure_exps rewrite_worker rewrite_wrapper shift_cb shift_vars subst substs update_cons)
open bvi_to_data (compile_part iAssign)
open bvl (Call mk_tick)
open bvl_const (SmartOp1 SmartOp2 SmartOp_flip case_op_const dest_EqualInt dest_simple)
open bvl_handle (LetLet OptionalLetLet_sing SmartLet can_raise can_raise1 compile_any compile_seqs dest_Seq dest_handle_If dest_handle_Let dest_handle_Raise handle_adj_vars handle_adj_vars1 handle_simp handle_simp_list make_handle)
open bvl_inline (is_rec_list is_rec_sing is_small is_small_list is_small_sing let_op_one must_inline tick_compile_prog tick_inline_all tick_inline_list tick_inline_sing)
open bvl_jump (Jump JumpList)
open bvl_to_bvi (AllocGlobal_code AllocGlobal_location ConcatByte_code ConcatByte_location FromListByte_code FromListByte_location InitGlobals_code InitGlobals_location InitGlobals_max ListLength_code ListLength_location SumListLength_code SumListLength_location ToListByte_code ToListByte_location compile_aux compile_exps_list compile_exps_sing compile_int compile_single destLet global_count_list global_count_sing stubs)
open closLang (BlockOp Cons Const ElemAt Fn IntOp MemOp Update block_op const const_part has_install has_install_list mem_op pure)
open clos_annotate (alt_free_letrec alt_free_list alt_free_sing annotate_sing const_0 get_var no_overlap shift_letrec shift_list shift_sing shifted_env)
open clos_call (GENLIST_Var calls calls_list calls_sing calls_sing_list code_list insert_each)
open clos_fvs (remove_fvs remove_fvs_let remove_fvs_list remove_fvs_sing)
open clos_interp (attach_interpreter clos_interp_el clos_interp_rev clos_interpreter clos_interpreter_body compile_init)
open clos_known (clos_approx clos_gen_noinline contains_closures gO_destApx get_size_sc get_size_sc_aux globalOpt inliningDecision isGlobal known known_op mk_Ticks val_approx)
open clos_letop (let_op let_op_let)
open clos_mti (collect_apps collect_args intro_multi)
open clos_number (renumber_code_locs renumber_code_locs_list)
open clos_op (ConjList MakeBool MakeInt SmartOp' cons_measure cons_op dest_Const dest_ElemAt dest_LenEq dest_Op dest_Op_Consts dest_Op_Nil dest_TagEq dest_TagLenEq dont_lift eq_any eq_direct eq_direct_const eq_direct_constant eq_direct_nil eq_op eq_pure eq_pure_list is_Var lift_exps)
open clos_ticks (remove_ticks remove_ticks_let)
open clos_to_bvl (add_part add_parts add_parts_list add_src_names build_aux build_recc_lets chain_exps code_for_recc_case code_merge code_sort code_split compile_common compile_const compile_exp_list compile_exp_sing force_thunk_code free_let generate_generic_app generate_partial_app_closure_fn generic_app_fn_location get_src_names get_src_names_list get_src_names_sing init_code init_globals mk_cl_call mk_const mk_el mk_label num_added_globals num_stubs part_hash partial_app_fn_location partial_app_fn_location_code partial_app_label_table_loc recc_Let recc_Let0 recc_Lets)
open cv_std (count_loop list_mapi)
open dataLang (Skip mk_ticks op_requires_names op_space_reset)
open data_live (is_pure)
open data_simp (pSeq simp)
open data_space (num_size op_space_req pMakeSpace part_space_req space)
open db_vars (db_to_set db_to_set_acc db_var_set has_var list_mk_Union mk_Union vars_from_list vars_to_list)
open displayLang (Tuple display_to_str_tree display_to_str_tree_list sExp)
open flatLang (SmartIf Var_local bool_id encode_ctor_tag pat_size)
open flat_pattern (compile_pat_bindings compile_pat_rhs compile_pats dec_name_to_num decode_dtree decode_guard decode_pos decode_test enc_num_to_name enc_num_to_name_aux encode_pat max_dec_name naive_pattern_match naive_pattern_matches op_sets_globals simp_guard sum_string_ords)
open flat_ticks (remove_ticks_decs remove_ticks_funs remove_ticks_pes)
open flat_to_clos (CopyByteAw8 CopyByteStr CopyWord_checked SmartCons arg1 arg2 compile_arith compile_lit compile_quot compile_rem compile_scan compile_shift compile_sign_differs compile_smallnum_arith compile_smallnum_div compile_smallnum_test compile_trunc_div compile_unsafe_index dest_Constants dest_nop dest_pat join_strings)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open jsonLang (num_to_hex_digit)
open misc (any_el app_list enumerate lookup_any zlookup)
open mlint (num_to_str)
open mlsexp (GrabLine str_tree)
open mlstring (implode mlstring mlstring_size)
open pattern_common (position)
open pattern_comp (comp get_pos insert_Any is_Any is_Or_row is_True is_const_row mk_Conj mk_Disj mk_If move_const_up pat_to_guard pats_to_code pats_to_guard take_until_Any)
open pattern_exh (add_head anys col_ctors ctor ctor_arity ctor_inter ctor_keep ctor_nub ctors_of default_mat default_row exh_all exh_rows expand expand_list mk_conses mk_prods mk_refs mk_rows or_rows spec_mat spec_mats spec_row tag_ctors)
open pattern_semantics (dGuard dTest dTree)
open presLang (add_name_hint arith_to_display asm_addr_to_display asm_arith_to_display asm_binop_to_display asm_cmp_to_display asm_fp_to_display asm_inst_to_display asm_memop_to_display asm_reg_imm_to_display ast_t_to_display ast_t_to_display_list attach_name bool_to_display bvi_to_display bvi_to_display_lets bvi_to_display_list bvl_to_display bvl_to_display_lets bvl_to_display_list clos_op_to_display clos_to_display clos_to_display_letrecs clos_to_display_lets clos_to_display_list commas const_part_to_display const_to_display const_to_display_list data_prog_to_display data_prog_to_display_list data_seqs display_num_as_varn div_round_to_display empty_item exp_to_display exp_to_display_list flat_op_to_display flat_pat_to_display flat_pat_to_display_list flat_to_display flat_to_display_list fp_bop_to_display fp_cmp_to_display fp_top_to_display fp_uop_to_display fun_flat_to_display_list fun_to_display_list id_to_display int_to_display item_with_num item_with_nums item_with_word lit_to_display lop_to_display num_set_to_display num_sets_to_display num_to_display num_to_hex num_to_hex_mlstring num_to_varn num_to_varn_aux num_to_varn_list op_to_display opb_to_display opt_con_to_display opw_to_display pat_exp_to_display_list pat_flat_to_display_list pat_to_display pat_to_display_list prim_type_to_display separate_lines shift_to_display source_to_display_dec source_to_display_dec_list stack_prog_to_display stack_prog_to_display_list stack_seqs store_name_to_display string_imp test_to_display thunk_mode_to_display thunk_op_to_display word_exp_to_display word_exp_to_display_list word_prog_to_display word_prog_to_display_handler word_prog_to_display_list word_prog_to_display_ret word_seqs word_size_to_display word_to_display ws_to_display)
open source_cv (from_ast_ast_arith from_ast_ast_ast_t from_ast_ast_dec from_ast_ast_div_round from_ast_ast_exp from_ast_ast_lit from_ast_ast_lop from_ast_ast_op from_ast_ast_opb from_ast_ast_pat from_ast_ast_prim_type from_ast_ast_shift from_ast_ast_test from_ast_ast_thunk_mode from_ast_ast_thunk_op from_ast_ast_word_size from_namespace_namespace_id from_namespace_namespace_namespace)
open source_dce (add_name alloc_app alloc_op can_remove dce_dec dce_decs dec_binds delete_name delete_names dest_int_lit empty_names free_vars_dec has_Denv_dec has_Denv_decs insert_mod is_used long_names lookup_mod open_free_dec open_free_decs prune_dec prune_pat prune_pat_list pure_exp_list pure_exp_pes strip_mod total_pat total_pat_list union_longs union_names upd_alist update_names)
open source_eval_init (eval_body eval_fail init_body prelude rename rename_id)
open source_let (dest_Let dest_Letrec lift_let lift_lets)
open source_lift_consts (allow_lift annotate_exp annotate_exps annotate_funs annotate_pes bind_all bump bump_all bump_pat bump_pats choose_name choose_names delete_all emit_dec emit_value is_Fun is_lit_shift is_shift_call is_shift_name is_trivial is_word64_lit lift_mode lift_tree make_local make_name maps_disjoint rename_var str_empty tree_exp tree_fvs tree_value)
open source_to_flat (Local alloc_defs alloc_env_ref alloc_tags alloc_tags1 astOp_to_flatOp compile_exps compile_flat compile_funs compile_pat compile_pes compile_var dest_call dest_inline dest_prim_call empty_env env_id_tuple environment environment_generation_store environment_store exp_info extend_env glob_alloc glob_info inline_app inline_op join_all_names join_all_names_aux lift_env lookup_inc make_varls next_indices om_tra open_compile_env pat_tups simple_dlet str_sep tick_n type_group_id_type var_name)
open spt_closure (closure_spt)
open sptree (lookup)
open stackLang (store_name)

/- HOL4: b2c (is_Any v) = cv_pattern_comp_is_Any (from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_comp_is_Any_thm (v : pattern_semantics.pat) :
    b2c (is_Any v) = cv_pattern_comp_is_Any (from_pattern_semantics_pattern_semantics_pat v) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (insert_Any v) =
  cv_pattern_comp_insert_Any (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) -/
theorem cv_pattern_comp_insert_Any_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (pattern_semantics.pat × α)) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (insert_Any v) =
      cv_pattern_comp_insert_Any (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) := by replayed

/- HOL4: from_pattern_common_pattern_common_position (get_pos v) = cv_pattern_comp_get_pos (from_list cv$Num v) -/
theorem cv_pattern_comp_get_pos_thm (v : List Nat) :
    from_pattern_common_pattern_common_position (get_pos v) = cv_pattern_comp_get_pos (from_list cv.Num v) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dTree (comp rows) =
  cv_pattern_comp_comp (from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv$Num) rows) -/
theorem cv_pattern_comp_comp_thm (rows : List (pattern_semantics.pat × Nat)) :
    from_pattern_semantics_pattern_semantics_dTree (comp rows) =
      cv_pattern_comp_comp (from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv.Num) rows) := by replayed

/- HOL4: cv$Num (pat_size_alt v) = cv_pat_size_alt (from_flatLang_flatLang_pat v) ∧
  cv$Num (pat_sizes_alt v) = cv_pat_sizes_alt (from_list from_flatLang_flatLang_pat v) -/
theorem cv_pat_size_alt_thm (v : flatLang.pat) :
    ∀ (v_1 : List flatLang.pat),
      cv.Num (pat_size_alt v) = cv_pat_size_alt (from_flatLang_flatLang_pat v) ∧
        cv.Num (pat_sizes_alt v_1) = cv_pat_sizes_alt (from_list from_flatLang_flatLang_pat v_1) := by replayed

/- HOL4: cv$Num partial_app_tag = cv$Num 31 -/
theorem cv_partial_app_tag_thm : cv.Num partial_app_tag = cv.Num 31 := by replayed

/- HOL4: cv$Num partial_app_label_table_loc = cv$Num 0 -/
theorem cv_partial_app_label_table_loc_thm : cv.Num partial_app_label_table_loc = cv.Num 0 := by replayed

/- HOL4: cv$Num (pair_size_lam_option_size_pair x_v) =
  cv_pair_size_lam_option_size_pair
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))) x_v) -/
theorem cv_pair_size_lam_option_size_pair_thm (x_v : Nat × Option (Nat × List (Nat × Nat))) :
    cv.Num (pair_size_lam_option_size_pair x_v) =
      cv_pair_size_lam_option_size_pair
        (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))) x_v) := by replayed

/- HOL4: cv$Num (pair_size_lam_list_size_pair_s x_v) =
  cv_pair_size_lam_list_size_pair_s (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)) x_v) -/
theorem cv_pair_size_lam_list_size_pair_s_thm (x_v : Nat × List (Nat × Nat)) :
    cv.Num (pair_size_lam_list_size_pair_s x_v) =
      cv_pair_size_lam_list_size_pair_s (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: cv$Num (pair_size_lam_lam x_v) = cv_pair_size_lam_lam (from_pair cv$Num cv$Num x_v) -/
theorem cv_pair_size_lam_lam_thm (x_v : Nat × Nat) :
    cv.Num (pair_size_lam_lam x_v) = cv_pair_size_lam_lam (from_pair cv.Num cv.Num x_v) := by replayed

/- HOL4: cv$Num (option_size_pair_size_lam_opti x_v) =
  cv_option_size_pair_size_lam_opti
    (from_option (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_v) -/
theorem cv_option_size_pair_size_lam_opti_thm (x_v : Option (Nat × Option (Nat × List (Nat × Nat)))) :
    cv.Num (option_size_pair_size_lam_opti x_v) =
      cv_option_size_pair_size_lam_opti
        (from_option (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_v) := by replayed

/- HOL4: cv$Num (option_size_pair_size_lam_list x_v) =
  cv_option_size_pair_size_lam_list (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem cv_option_size_pair_size_lam_list_thm (x_v : Option (Nat × List (Nat × Nat))) :
    cv.Num (option_size_pair_size_lam_list x_v) =
      cv_option_size_pair_size_lam_list (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: from_option f_a (OPTION_JOIN v) = cv_option_OPTION_JOIN (from_option (from_option f_a) v) -/
theorem cv_option_OPTION_JOIN_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : Option (Option α)) :
    from_option f_a (OPTION_JOIN v) = cv_option_OPTION_JOIN (from_option (from_option f_a) v) := by replayed

/- HOL4: from_option from_bvi_bvi_exp (OPTION_MAP_Tick_rewrite_wrappe x_v) =
  cv_OPTION_MAP_Tick_rewrite_wrappe (from_option from_bvi_bvi_exp x_v) -/
theorem cv_OPTION_MAP_Tick_rewrite_wrappe_thm (x_v : Option bvi.exp) :
    from_option from_bvi_bvi_exp (OPTION_MAP_Tick_rewrite_wrappe x_v) =
      cv_OPTION_MAP_Tick_rewrite_wrappe (from_option from_bvi_bvi_exp x_v) := by replayed

/- HOL4: from_option cv$Num (OPTION_MAP_FST_SND x_v) =
  cv_OPTION_MAP_FST_SND (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem cv_OPTION_MAP_FST_SND_thm (x_v : Option (Nat × List (Nat × Nat))) :
    from_option cv.Num (OPTION_MAP_FST_SND x_v) =
      cv_OPTION_MAP_FST_SND (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: from_list f_a (opt_cons v l) = cv_opt_cons (from_option f_a v) (from_list f_a l) -/
theorem cv_opt_cons_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : Option α) (l : List α) :
    from_list f_a (opt_cons v l) = cv_opt_cons (from_option f_a v) (from_list f_a l) := by replayed

/- HOL4: cv$Num (num_size_acc n acc) = cv_num_size_acc (cv$Num n) (cv$Num acc) -/
theorem cv_num_size_acc_thm (n : Nat) (acc : Nat) :
    cv.Num (num_size_acc n acc) = cv_num_size_acc (cv.Num n) (cv.Num acc) := by replayed

/- HOL4: cv$Num num_added_globals = cv$Num 1 -/
theorem cv_num_added_globals_thm : cv.Num num_added_globals = cv.Num 1 := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b (from_pair f_c f_d) (nsMap_alt data v) =
  cv_nsMap_alt (f_d data) (from_namespace_namespace_namespace f_a f_b f_c v) ∧
  from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b (from_pair f_c f_d))) (nsMap_alts data v) =
  cv_nsMap_alts (f_d data) (from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b f_c)) v) -/
theorem cv_nsMap_alt_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (data : δ) (v : «namespace».namespace α β γ) :
    ∀ (v_1 : List (α × «namespace».namespace α β γ)),
      from_namespace_namespace_namespace f_a f_b (from_pair f_c f_d) (nsMap_alt data v) =
          cv_nsMap_alt (f_d data) (from_namespace_namespace_namespace f_a f_b f_c v) ∧
        from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b (from_pair f_c f_d))) (nsMap_alts data v_1) =
          cv_nsMap_alts (f_d data) (from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b f_c)) v_1) := by replayed

/- HOL4: b2c (no_Open_alt v) = cv_no_Open_alt (from_ast_ast_exp v) ∧
  b2c (no_Open_list v) = cv_no_Open_list (from_list from_ast_ast_exp v) ∧
  b2c (no_Open_pes v) = cv_no_Open_pes (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v) ∧
  b2c (no_Open_funs v) =
  cv_no_Open_funs
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       v) -/
theorem cv_no_Open_alt_thm (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      b2c (no_Open_alt v) = cv_no_Open_alt (from_ast_ast_exp v) ∧
        b2c (no_Open_list v_1) = cv_no_Open_list (from_list from_ast_ast_exp v_1) ∧
          b2c (no_Open_pes v_2) = cv_no_Open_pes (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2) ∧
            b2c (no_Open_funs v_3) =
              cv_no_Open_funs
                (from_list
                  (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                  v_3) := by replayed

/- HOL4: cv$Num nil_tag = cv$Num 0 -/
theorem cv_nil_tag_thm : cv.Num nil_tag = cv.Num 0 := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (nsSing n x) = cv_namespace_nsSing (f_b n) (f_c x) -/
theorem cv_namespace_nsSing_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (n : β) (x : γ) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».nsSing n x) = cv_namespace_nsSing (f_b n) (f_c x) := by replayed

/- HOL4:  [.]
from_option (from_namespace_namespace_namespace f_m f_n f_v) (nsOpen path env) =
  cv_namespace_nsOpen (from_list f_m path) (from_namespace_namespace_namespace f_m f_n f_v env) -/
theorem cv_namespace_nsOpen_thm {m n v : Type} [Nonempty m] [Nonempty n] [Nonempty v] (f_m : m → cv) (t_m : cv → m) (f_n : n → cv) (f_v : v → cv) (path : List m) (env : «namespace».namespace m n v) :
    from_to f_m t_m →
      from_option (from_namespace_namespace_namespace f_m f_n f_v) («namespace».nsOpen path env) =
        cv_namespace_nsOpen (from_list f_m path) (from_namespace_namespace_namespace f_m f_n f_v env) := by replayed

/- HOL4:  [.]
from_option (from_namespace_namespace_namespace f_m f_n f_v) (nsLookupMod v0 v) =
  cv_namespace_nsLookupMod (from_namespace_namespace_namespace f_m f_n f_v v0) (from_list f_m v) -/
theorem cv_namespace_nsLookupMod_thm {m n vT : Type} [Nonempty m] [Nonempty n] [Nonempty vT] (f_m : m → cv) (t_m : cv → m) (f_n : n → cv) (f_v : vT → cv) (v0 : «namespace».namespace m n vT) (v : List m) :
    from_to f_m t_m →
      from_option (from_namespace_namespace_namespace f_m f_n f_v) («namespace».nsLookupMod v0 v) =
        cv_namespace_nsLookupMod (from_namespace_namespace_namespace f_m f_n f_v v0) (from_list f_m v) := by replayed

/- HOL4:  [..]
from_option f_v (nsLookup v0 v) =
  cv_namespace_nsLookup (from_namespace_namespace_namespace f_m f_n f_v v0) (from_namespace_namespace_id f_m f_n v) -/
theorem cv_namespace_nsLookup_thm {m n vT : Type} [Nonempty m] [Nonempty n] [Nonempty vT] (f_m : m → cv) (t_m : cv → m) (f_n : n → cv) (t_n : cv → n) (f_v : vT → cv) (v0 : «namespace».namespace m n vT) (v : «namespace».id m n) :
    from_to f_m t_m →
      from_to f_n t_n →
        from_option f_v («namespace».nsLookup v0 v) =
          cv_namespace_nsLookup (from_namespace_namespace_namespace f_m f_n f_v v0)
            (from_namespace_namespace_id f_m f_n v) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (nsLift mn env) =
  cv_namespace_nsLift (f_a mn) (from_namespace_namespace_namespace f_a f_b f_c env) -/
theorem cv_namespace_nsLift_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (mn : α) (env : «namespace».namespace α β γ) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».nsLift mn env) =
      cv_namespace_nsLift (f_a mn) (from_namespace_namespace_namespace f_a f_b f_c env) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c nsEmpty = cv_namespace_nsEmpty (cv$Num 0) -/
theorem cv_namespace_nsEmpty_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    from_namespace_namespace_namespace f_a f_b f_c «namespace».nsEmpty = cv_namespace_nsEmpty (cv.Num 0) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (nsBindList l e) =
  cv_namespace_nsBindList (from_list (from_pair f_b f_c) l) (from_namespace_namespace_namespace f_a f_b f_c e) -/
theorem cv_namespace_nsBindList_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (l : List (β × γ)) (e : «namespace».namespace α β γ) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».nsBindList l e) =
      cv_namespace_nsBindList (from_list (from_pair f_b f_c) l) (from_namespace_namespace_namespace f_a f_b f_c e) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (nsBind k x v) =
  cv_namespace_nsBind (f_b k) (f_c x) (from_namespace_namespace_namespace f_a f_b f_c v) -/
theorem cv_namespace_nsBind_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (k : β) (x : γ) (v : «namespace».namespace α β γ) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».nsBind k x v) =
      cv_namespace_nsBind (f_b k) (f_c x) (from_namespace_namespace_namespace f_a f_b f_c v) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (nsAppend v0 v) =
  cv_namespace_nsAppend (from_namespace_namespace_namespace f_a f_b f_c v0)
    (from_namespace_namespace_namespace f_a f_b f_c v) -/
theorem cv_namespace_nsAppend_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (v0 : «namespace».namespace α β γ) (v : «namespace».namespace α β γ) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».nsAppend v0 v) =
      cv_namespace_nsAppend (from_namespace_namespace_namespace f_a f_b f_c v0)
        (from_namespace_namespace_namespace f_a f_b f_c v) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (alist_to_ns a) =
  cv_namespace_alist_to_ns (from_list (from_pair f_b f_c) a) -/
theorem cv_namespace_alist_to_ns_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (a : List (β × γ)) :
    from_namespace_namespace_namespace f_a f_b f_c («namespace».alist_to_ns a) =
      cv_namespace_alist_to_ns (from_list (from_pair f_b f_c) a) := by replayed

/- HOL4: naive_pattern_match_clocked_pre v0 t v ⇒
  from_flatLang_flatLang_exp (naive_pattern_match_clocked v0 t v) =
  cv_naive_pattern_match_clocked (cv$Num v0) (from_backend_common_backend_common_tra t)
    (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v) -/
theorem cv_naive_pattern_match_clocked_thm (v0 : Nat) (t : tra) (v : List (flatLang.pat × flatLang.exp)) :
    naive_pattern_match_clocked_pre v0 t v →
      from_flatLang_flatLang_exp (naive_pattern_match_clocked v0 t v) =
        cv_naive_pattern_match_clocked (cv.Num v0) (from_backend_common_backend_common_tra t)
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v) := by replayed

/- HOL4: cv$Num (mlstring_size v) = cv_mlstring_mlstring_size (from_mlstring_mlstring_mlstring v) -/
theorem cv_mlstring_mlstring_size_thm (v : mlstring) :
    cv.Num (mlstring_size v) = cv_mlstring_mlstring_size (from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_sub x1 x2) = cv_mk_sub (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) -/
theorem cv_mk_sub_thm (x1 : bvl.exp) (x2 : bvl.exp) :
    from_bvl_bvl_exp (mk_sub x1 x2) = cv_mk_sub (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_mul x1 x2) = cv_mk_mul (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) -/
theorem cv_mk_mul_thm (x1 : bvl.exp) (x2 : bvl.exp) :
    from_bvl_bvl_exp (mk_mul x1 x2) = cv_mk_mul (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_add x1 x2) = cv_mk_add (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) -/
theorem cv_mk_add_thm (x1 : bvl.exp) (x2 : bvl.exp) :
    from_bvl_bvl_exp (mk_add x1 x2) = cv_mk_add (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_add_const x1 c2) = cv_mk_add_const (from_bvl_bvl_exp x1) (from_int c2) -/
theorem cv_mk_add_const_thm (x1 : bvl.exp) (c2 : Int) :
    from_bvl_bvl_exp (mk_add_const x1 c2) = cv_mk_add_const (from_bvl_bvl_exp x1) (from_int c2) := by replayed

/- HOL4: cv$Num (zlookup m k) = cv_misc_zlookup (from_sptree_sptree_spt cv$Num m) (cv$Num k) -/
theorem cv_misc_zlookup_thm (m : spt Nat) (k : Nat) :
    cv.Num (zlookup m k) = cv_misc_zlookup (from_sptree_sptree_spt cv.Num m) (cv.Num k) := by replayed

/- HOL4: f_a (lookup_any x sp d) = cv_misc_lookup_any (cv$Num x) (from_sptree_sptree_spt f_a sp) (f_a d) -/
theorem cv_misc_lookup_any_thm {α : Type} [Nonempty α] (f_a : α → cv) (x : Nat) (sp : spt α) (d : α) :
    f_a (lookup_any x sp d) = cv_misc_lookup_any (cv.Num x) (from_sptree_sptree_spt f_a sp) (f_a d) := by replayed

/- HOL4: from_list (from_pair cv$Num f_a) (enumerate n v) = cv_misc_enumerate (cv$Num n) (from_list f_a v) -/
theorem cv_misc_enumerate_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Nat) (v : List α) :
    from_list (from_pair cv.Num f_a) (enumerate n v) = cv_misc_enumerate (cv.Num n) (from_list f_a v) := by replayed

/- HOL4: f_a (any_el n v d) = cv_misc_any_el (cv$Num n) (from_list f_a v) (f_a d) -/
theorem cv_misc_any_el_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Nat) (v : List α) (d : α) :
    f_a (any_el n v d) = cv_misc_any_el (cv.Num n) (from_list f_a v) (f_a d) := by replayed

/- HOL4: (merge_alt_pre v0 v ⇒
   from_clos_known_clos_known_val_approx (merge_alt v0 v) =
   cv_merge_alt (from_clos_known_clos_known_val_approx v0) (from_clos_known_clos_known_val_approx v)) ∧
  (merge_alts_pre v0 v ⇒
   from_list from_clos_known_clos_known_val_approx (merge_alts v0 v) =
   cv_merge_alts (from_list from_clos_known_clos_known_val_approx v0)
     (from_list from_clos_known_clos_known_val_approx v)) -/
theorem cv_merge_alt_thm (v0 : val_approx) (v : val_approx) :
    ∀ (v0_1 v_1 : List val_approx),
      (merge_alt_pre v0 v →
          from_clos_known_clos_known_val_approx (merge_alt v0 v) =
            cv_merge_alt (from_clos_known_clos_known_val_approx v0) (from_clos_known_clos_known_val_approx v)) ∧
        (merge_alts_pre v0_1 v_1 →
          from_list from_clos_known_clos_known_val_approx (merge_alts v0_1 v_1) =
            cv_merge_alts (from_list from_clos_known_clos_known_val_approx v0_1)
              (from_list from_clos_known_clos_known_val_approx v_1)) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (MAP_Var x_v) = cv_MAP_Var (from_list cv$Num x_v) -/
theorem cv_MAP_Var_thm (x_v : List Nat) :
    from_list from_bvl_bvl_exp (MAP_Var x_v) = cv_MAP_Var (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_flatLang_flatLang_exp (MAP_Var_local_None_CONS_implod x_v) =
  cv_MAP_Var_local_None_CONS_implod (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_Var_local_None_CONS_implod_thm (x_v : List mlstring) :
    from_list from_flatLang_flatLang_exp (MAP_Var_local_None_CONS_implod x_v) =
      cv_MAP_Var_local_None_CONS_implod (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
    (MAP_UNCURRY_lam_UNCURRY_lam_la x_v) =
  cv_MAP_UNCURRY_lam_UNCURRY_lam_la
    (from_list (from_pair cv$Num (from_pair (from_pair cv$Num from_bvi_bvi_exp) from_mlstring_mlstring_mlstring)) x_v) -/
theorem cv_MAP_UNCURRY_lam_UNCURRY_lam_la_thm (x_v : List (Nat × (Nat × bvi.exp) × mlstring)) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
        (MAP_UNCURRY_lam_UNCURRY_lam_la x_v) =
      cv_MAP_UNCURRY_lam_UNCURRY_lam_la
        (from_list (from_pair cv.Num (from_pair (from_pair cv.Num from_bvi_bvi_exp) from_mlstring_mlstring_mlstring)) x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_String x_v) =
  cv_MAP_String (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_String_thm (x_v : List mlstring) :
    from_list from_displayLang_displayLang_sExp (MAP_String x_v) =
      cv_MAP_String (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_string_imp_num_to_varn_lis x_v) =
  cv_MAP_string_imp_num_to_varn_lis (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_string_imp_num_to_varn_lis_thm (x_v : List mlstring) :
    from_list from_displayLang_displayLang_sExp (MAP_string_imp_num_to_varn_lis x_v) =
      cv_MAP_string_imp_num_to_varn_lis (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_part_space_req x_v) = cv_MAP_part_space_req (from_list from_closLang_closLang_const_part x_v) -/
theorem cv_MAP_part_space_req_thm (x_v : List const_part) :
    from_list cv.Num (MAP_part_space_req x_v) = cv_MAP_part_space_req (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_ORD_explode x_v) = cv_MAP_ORD_explode (from_list from_char x_v) -/
theorem cv_MAP_ORD_explode_thm (x_v : List char) :
    from_list cv.Num (MAP_ORD_explode x_v) = cv_MAP_ORD_explode (from_list from_char x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a)))
    (MAP_optimise x_v y_cut_size y_split_seq) =
  cv_MAP_optimise (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) x_v)
    (cv$Num y_cut_size) (b2c y_split_seq) -/
theorem cv_MAP_optimise_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × Nat × bvl.exp × α)) (y_cut_size : Nat) (y_split_seq : Prop) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a)))
        (MAP_optimise x_v y_cut_size y_split_seq) =
      cv_MAP_optimise (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) x_v)
        (cv.Num y_cut_size) (b2c y_split_seq) := by replayed

/- HOL4: from_list cv$Num (MAP_o_pat_size_FST x_v) =
  cv_MAP_o_pat_size_FST
    (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)) x_v) -/
theorem cv_MAP_o_pat_size_FST_thm (x_v : List (flatLang.pat × Nat × flatLang.exp)) :
    from_list cv.Num (MAP_o_pat_size_FST x_v) =
      cv_MAP_o_pat_size_FST
        (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)) x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_o_pat_size_FST_1 x_v) =
  cv_MAP_o_pat_size_FST_1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) -/
theorem cv_MAP_o_pat_size_FST_1_thm (x_v : List (flatLang.pat × flatLang.exp)) :
    from_list cv.Num (MAP_o_pat_size_FST_1 x_v) =
      cv_MAP_o_pat_size_FST_1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) := by replayed

/- HOL4: from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP_o_FST_SND x_v) =
  cv_MAP_o_FST_SND
    (from_list
       (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
          (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
             (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op)))) x_v) -/
theorem cv_MAP_o_FST_SND_thm (x_v : List (List v_ty × v_ty × Prop × Option assoc_op)) :
    from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP_o_FST_SND x_v) =
      cv_MAP_o_FST_SND
        (from_list
          (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
            (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
              (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op))))
          x_v) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (MAP_o_FST_o_SND_SND x_v) =
  cv_MAP_o_FST_o_SND_SND
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))) x_v) -/
theorem cv_MAP_o_FST_o_SND_SND_thm (x_v : List (Nat × Nat × closLang.exp × metadata)) :
    from_list from_closLang_closLang_exp (MAP_o_FST_o_SND_SND x_v) =
      cv_MAP_o_FST_o_SND_SND
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (MAP_num_to_str_MAP_FST_toSorte x_v) =
  cv_MAP_num_to_str_MAP_FST_toSorte (from_list cv$Num x_v) -/
theorem cv_MAP_num_to_str_MAP_FST_toSorte_thm (x_v : List Nat) :
    from_list from_mlstring_mlstring_mlstring (MAP_num_to_str_MAP_FST_toSorte x_v) =
      cv_MAP_num_to_str_MAP_FST_toSorte (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_num_to_display x_v) = cv_MAP_num_to_display (from_list cv$Num x_v) -/
theorem cv_MAP_num_to_display_thm (x_v : List Nat) :
    from_list from_displayLang_displayLang_sExp (MAP_num_to_display x_v) = cv_MAP_num_to_display (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_bvi_bvi_exp (MAP_lam_Var x_v) = cv_MAP_lam_Var (from_list cv$Num x_v) -/
theorem cv_MAP_lam_Var_thm (x_v : List Nat) :
    from_list from_bvi_bvi_exp (MAP_lam_Var x_v) = cv_MAP_lam_Var (from_list cv.Num x_v) := by replayed

/- HOL4: from_list (from_option from_mlstring_mlstring_mlstring) (MAP_lam_SOME_FST x_v) =
  cv_MAP_lam_SOME_FST
    (from_list
       (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
       x_v) -/
theorem cv_MAP_lam_SOME_FST_thm (x_v : List (mlstring × mlstring × flatLang.exp)) :
    from_list (from_option from_mlstring_mlstring_mlstring) (MAP_lam_SOME_FST x_v) =
      cv_MAP_lam_SOME_FST
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
          x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_Tupl x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_Tupl
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_Tupl_thm (x_v : List (mlstring × List ast_t)) :
    from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_Tupl x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_Tupl
        (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)) x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_Tupl_1 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_Tupl_1_thm (x_v : List (Nat × Nat)) :
    from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_Tupl_1 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_lam_pair_CASE_lam_lam_pair x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_thm (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    from_list cv.Num (MAP_lam_pair_CASE_lam_lam_pair x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
          x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_9 x_v y_v y_v0) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_9
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) (cv$Num y_v) (b2c y_v0) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_9_thm (x_v : List (Nat × Nat × bvl.exp × metadata)) (y_v : Nat) (y_v0 : Prop) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_9 x_v y_v y_v0) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_9
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          x_v)
        (cv.Num y_v) (b2c y_v0) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_8 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_8
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_8_thm (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_8 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_8
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_7 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_7
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_7_thm (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_7 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_7
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (MAP_lam_pair_CASE_lam_lam_pair_6 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_6
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_6_thm (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    from_list from_bvl_bvl_exp (MAP_lam_pair_CASE_lam_lam_pair_6 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_6
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))
    (MAP_lam_pair_CASE_lam_lam_pair_5 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_5
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_5_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × Nat × bvi.exp × α)) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)))
        (MAP_lam_pair_CASE_lam_lam_pair_5 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_5
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_4 x_v y_v y_max_app) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_4 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_v)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv$Num y_max_app) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_4_thm (x_v : List (Nat × Nat × bvl.exp)) (y_v : spt mlstring) (y_max_app : Nat) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_4 x_v y_v y_max_app) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_4 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_v)
        (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv.Num y_max_app) := by replayed

/- HOL4: from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d))) (MAP_lam_pair_CASE_lam_lam_pair_3 x_v y_md) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_3 (from_list (from_pair f_a (from_pair f_b f_c)) x_v) (f_d y_md) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_3_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (x_v : List (α × β × γ)) (y_md : δ) :
    from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d))) (MAP_lam_pair_CASE_lam_lam_pair_3 x_v y_md) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_3 (from_list (from_pair f_a (from_pair f_b f_c)) x_v) (f_d y_md) := by replayed

/- HOL4: from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b)))
    (MAP_lam_pair_CASE_lam_lam_pair_2 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_2
    (from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_2_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (x_v : List (α × Nat × closLang.exp × β)) :
    from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b)))
        (MAP_lam_pair_CASE_lam_lam_pair_2 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_2
        (from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b))) x_v) := by replayed

/- HOL4: from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
    (MAP_lam_pair_CASE_lam_lam_pair_1 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_1
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_1_thm (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    from_list
        (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
        (MAP_lam_pair_CASE_lam_lam_pair_1 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_1
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
          x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_pair_15 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_15
    (from_list
       (from_pair (from_list from_mlstring_mlstring_mlstring)
          (from_pair from_mlstring_mlstring_mlstring
             (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_15_thm (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) :
    from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_pair_15 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_15
        (from_list
          (from_pair (from_list from_mlstring_mlstring_mlstring)
            (from_pair from_mlstring_mlstring_mlstring
              (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)))))
          x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_pair_14 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_14
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_14_thm (x_v : List (mlstring × mlstring × ast.exp)) :
    from_list from_displayLang_displayLang_sExp (MAP_lam_pair_CASE_lam_lam_pair_14 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_14
        (from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_13 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_13
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_13_thm (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_13 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_13
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_12 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_12
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_12_thm (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_12 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_12
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_11 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_11
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_11_thm (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_11 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_11
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP_lam_pair_CASE_lam_lam_pair_10 x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_10
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair_10_thm (x_v : List (Nat × Nat × bvi.exp × metadata)) :
    from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
        (MAP_lam_pair_CASE_lam_lam_pair_10 x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair_10
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
          x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (MAP_lam_pair_CASE_lam_lam___en x_v y_v0) =
  cv_MAP_lam_pair_CASE_lam_lam___en (from_list (from_pair cv$Num cv$Num) x_v) (cv$Num y_v0) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___en_thm (x_v : List (Nat × Nat)) (y_v0 : Nat) :
    from_list (from_pair cv.Num cv.Num) (MAP_lam_pair_CASE_lam_lam___en x_v y_v0) =
      cv_MAP_lam_pair_CASE_lam_lam___en (from_list (from_pair cv.Num cv.Num) x_v) (cv.Num y_v0) := by replayed

/- HOL4: from_list (from_pair f_b (from_pair f_c f_d)) (MAP_lam_pair_CASE_lam_lam____ x_v y_data) =
  cv_MAP_lam_pair_CASE_lam_lam____ (from_list (from_pair f_b f_c) x_v) (f_d y_data) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_____thm {β γ δ : Type} [Nonempty β] [Nonempty γ] [Nonempty δ] (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (x_v : List (β × γ)) (y_data : δ) :
    from_list (from_pair f_b (from_pair f_c f_d)) (MAP_lam_pair_CASE_lam_lam____ x_v y_data) =
      cv_MAP_lam_pair_CASE_lam_lam____ (from_list (from_pair f_b f_c) x_v) (f_d y_data) := by replayed

/- HOL4: from_list cv$Num (MAP_lam_pair_CASE_lam_lam_____ x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_____ (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam______thm (x_v : List (closLang.exp × closLang.exp)) :
    from_list cv.Num (MAP_lam_pair_CASE_lam_lam_____ x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_____ (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: from_list
    (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
       (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)))
    (MAP_lam_LET_lam_LET_lam_____FS x_v y_v2 y_v1) =
  cv_MAP_lam_LET_lam_LET_lam_____FS (from_list (from_pair cv$Num from_flatLang_flatLang_pat) x_v) (cv$Num y_v2)
    (from_backend_common_backend_common_tra y_v1) -/
theorem cv_MAP_lam_LET_lam_LET_lam_____FS_thm (x_v : List (Nat × flatLang.pat)) (y_v2 : Nat) (y_v1 : tra) :
    from_list
        (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
        (MAP_lam_LET_lam_LET_lam_____FS x_v y_v2 y_v1) =
      cv_MAP_lam_LET_lam_LET_lam_____FS (from_list (from_pair cv.Num from_flatLang_flatLang_pat) x_v) (cv.Num y_v2)
        (from_backend_common_backend_common_tra y_v1) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (MAP_lam_join_strings_FST x_v y_v0) =
  cv_MAP_lam_join_strings_FST
    (from_list
       (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
       x_v) (from_mlstring_mlstring_mlstring y_v0) -/
theorem cv_MAP_lam_join_strings_FST_thm (x_v : List (mlstring × mlstring × flatLang.exp)) (y_v0 : mlstring) :
    from_list from_mlstring_mlstring_mlstring (MAP_lam_join_strings_FST x_v y_v0) =
      cv_MAP_lam_join_strings_FST
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
          x_v)
        (from_mlstring_mlstring_mlstring y_v0) := by replayed

/- HOL4: from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name)
    (MAP_lam___Local_None x_v) = cv_MAP_lam___Local_None (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_lam___Local_None_thm (x_v : List mlstring) :
    from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name)
        (MAP_lam___Local_None x_v) =
      cv_MAP_lam___Local_None (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (MAP_K_mk_const_0 x_v) = cv_MAP_K_mk_const_0 (from_list cv$Num x_v) -/
theorem cv_MAP_K_mk_const_0_thm (x_v : List Nat) :
    from_list from_bvl_bvl_exp (MAP_K_mk_const_0 x_v) = cv_MAP_K_mk_const_0 (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_mlsexp_mlsexp_str_tree (MAP_GrabLine_display_to_str_tr x_v) =
  cv_MAP_GrabLine_display_to_str_tr (from_list from_mlsexp_mlsexp_str_tree x_v) -/
theorem cv_MAP_GrabLine_display_to_str_tr_thm (x_v : List str_tree) :
    from_list from_mlsexp_mlsexp_str_tree (MAP_GrabLine_display_to_str_tr x_v) =
      cv_MAP_GrabLine_display_to_str_tr (from_list from_mlsexp_mlsexp_str_tree x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_get_var x_v y_i y_l y_m) =
  cv_MAP_get_var (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_i) (cv$Num y_l) (cv$Num y_m) -/
theorem cv_MAP_get_var_thm (x_v : List Nat) (y_i : spt Nat) (y_l : Nat) (y_m : Nat) :
    from_list cv.Num (MAP_get_var x_v y_i y_l y_m) =
      cv_MAP_get_var (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_i) (cv.Num y_l) (cv.Num y_m) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (MAP_delete_var x_v) = cv_MAP_delete_var (from_list from_bvl_bvl_exp x_v) -/
theorem cv_MAP_delete_var_thm (x_v : List bvl.exp) :
    from_list from_bvl_bvl_exp (MAP_delete_var x_v) = cv_MAP_delete_var (from_list from_bvl_bvl_exp x_v) := by replayed

/- HOL4: from_list from_bvi_bvi_exp (MAP_delete_var_1 x_v) = cv_MAP_delete_var_1 (from_list from_bvi_bvi_exp x_v) -/
theorem cv_MAP_delete_var_1_thm (x_v : List bvi.exp) :
    from_list from_bvi_bvi_exp (MAP_delete_var_1 x_v) = cv_MAP_delete_var_1 (from_list from_bvi_bvi_exp x_v) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_const_part_to_display x_v) =
  cv_MAP_const_part_to_display (from_list from_closLang_closLang_const_part x_v) -/
theorem cv_MAP_const_part_to_display_thm (x_v : List const_part) :
    from_list from_displayLang_displayLang_sExp (MAP_const_part_to_display x_v) =
      cv_MAP_const_part_to_display (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: from_list from_flatLang_flatLang_exp (MAP_compile_pat_rhs x_v y_v y_i y_t) =
  cv_MAP_compile_pat_rhs (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
    (from_flatLang_flatLang_exp y_v) (cv$Num y_i) (from_backend_common_backend_common_tra y_t) -/
theorem cv_MAP_compile_pat_rhs_thm (x_v : List (flatLang.pat × flatLang.exp)) (y_v : flatLang.exp) (y_i : Nat) (y_t : tra) :
    from_list from_flatLang_flatLang_exp (MAP_compile_pat_rhs x_v y_v y_i y_t) =
      cv_MAP_compile_pat_rhs (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
        (from_flatLang_flatLang_exp y_v) (cv.Num y_i) (from_backend_common_backend_common_tra y_t) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a))) (MAP_compile_part x_v) =
  cv_MAP_compile_part (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) x_v) -/
theorem cv_MAP_compile_part_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × Nat × bvi.exp × α)) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a))) (MAP_compile_part x_v) =
      cv_MAP_compile_part (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) x_v) := by replayed

/- HOL4: from_list from_flatLang_flatLang_exp (MAP_compile_dec_remove_ticks_d x_v y_pcfg) =
  cv_MAP_compile_dec_remove_ticks_d (from_list from_flatLang_flatLang_exp x_v)
    (from_flat_pattern_flat_pattern_config y_pcfg) -/
theorem cv_MAP_compile_dec_remove_ticks_d_thm (x_v : List flatLang.exp) (y_pcfg : flat_pattern.config) :
    from_list from_flatLang_flatLang_exp (MAP_compile_dec_remove_ticks_d x_v y_pcfg) =
      cv_MAP_compile_dec_remove_ticks_d (from_list from_flatLang_flatLang_exp x_v)
        (from_flat_pattern_flat_pattern_config y_pcfg) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (MAP_ast_t_to_display x_v) =
  cv_MAP_ast_t_to_display (from_list from_ast_ast_ast_t x_v) -/
theorem cv_MAP_ast_t_to_display_thm (x_v : List ast_t) :
    from_list from_displayLang_displayLang_sExp (MAP_ast_t_to_display x_v) =
      cv_MAP_ast_t_to_display (from_list from_ast_ast_ast_t x_v) := by replayed

/- HOL4: from_list cv$Num (MAP__ x_v y_v) = cv_MAP__ (from_list cv$Num x_v) (cv$Num y_v) -/
theorem cv_MAP___thm (x_v : List Nat) (y_v : Nat) :
    from_list cv.Num (MAP__ x_v y_v) = cv_MAP__ (from_list cv.Num x_v) (cv.Num y_v) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP2_lam_lam_pair_CASE_lam_lam x_v x_v0 y_v y_max_app) =
  cv_MAP2_lam_lam_pair_CASE_lam_lam (from_list from_bvl_bvl_exp x_v)
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))) x_v0)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv$Num y_max_app) -/
theorem cv_MAP2_lam_lam_pair_CASE_lam_lam_thm (x_v : List bvl.exp) (x_v0 : List (Nat × Nat × closLang.exp × metadata)) (y_v : spt mlstring) (y_max_app : Nat) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (MAP2_lam_lam_pair_CASE_lam_lam x_v x_v0 y_v y_max_app) =
      cv_MAP2_lam_lam_pair_CASE_lam_lam (from_list from_bvl_bvl_exp x_v)
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
          x_v0)
        (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv.Num y_max_app) := by replayed

/- HOL4: from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP2_decide_ty x_v x_v0) =
  cv_MAP2_decide_ty (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v) (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v0) -/
theorem cv_MAP2_decide_ty_thm (x_v : List v_ty) (x_v0 : List v_ty) :
    from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP2_decide_ty x_v x_v0) =
      cv_MAP2_decide_ty (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v)
        (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v0) := by replayed

/- HOL4: from_list (from_pair cv$Num from_bvl_bvl_exp) (MAP2_code_for_recc_case_MAP_FS x_v x_v0 y_v) =
  cv_MAP2_code_for_recc_case_MAP_FS (from_list from_bvl_bvl_exp x_v) (from_list cv$Num x_v0) (cv$Num y_v) -/
theorem cv_MAP2_code_for_recc_case_MAP_FS_thm (x_v : List bvl.exp) (x_v0 : List Nat) (y_v : Nat) :
    from_list (from_pair cv.Num from_bvl_bvl_exp) (MAP2_code_for_recc_case_MAP_FS x_v x_v0 y_v) =
      cv_MAP2_code_for_recc_case_MAP_FS (from_list from_bvl_bvl_exp x_v) (from_list cv.Num x_v0) (cv.Num y_v) := by replayed

/- HOL4: from_flatLang_flatLang_exp (make_varls_alt idx v) =
  cv_make_varls_alt (cv$Num idx) (from_list from_mlstring_mlstring_mlstring v) -/
theorem cv_make_varls_alt_thm (idx : Nat) (v : List mlstring) :
    from_flatLang_flatLang_exp (make_varls_alt idx v) =
      cv_make_varls_alt (cv.Num idx) (from_list from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: (lower_alt_pre mode bound ren st v ⇒
   from_pair from_ast_ast_exp (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
     (lower_alt mode bound ren st v) =
   cv_lower_alt (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap from_unit bound)
     (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
     (from_source_lift_consts_source_lift_consts_lift_tree v)) ∧
  (lifts_alt_pre mode bound ren st v ⇒
   from_pair (from_list from_ast_ast_exp)
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
     (lifts_alt mode bound ren st v) =
   cv_lifts_alt (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap from_unit bound)
     (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
     (from_list from_source_lift_consts_source_lift_consts_lift_tree v)) ∧
  (pes_alt_pre mode bound ren st v0 v ⇒
   from_pair (from_list (from_pair from_ast_ast_pat from_ast_ast_exp))
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
     (pes_alt mode bound ren st v0 v) =
   cv_pes_alt (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap from_unit bound)
     (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
     (from_list from_ast_ast_pat v0) (from_list from_source_lift_consts_source_lift_consts_lift_tree v)) ∧
  (funs_alt_pre bound ren st v0 v ⇒
   from_pair
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)))
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
     (funs_alt bound ren st v0 v) =
   cv_funs_alt (from_mlstring_fmap from_unit bound) (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
     (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
     (from_list (from_pair from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0)
     (from_list from_source_lift_consts_source_lift_consts_lift_tree v)) -/
theorem cv_lower_alt_thm (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit) (v : lift_tree) :
    ∀ (v_1 : List lift_tree) (v0 : List ast.pat) (v0_1 : List (mlstring × mlstring)),
      (lower_alt_pre mode bound ren st v →
          from_pair from_ast_ast_exp
              (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
              (lower_alt mode bound ren st v) =
            cv_lower_alt (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap from_unit bound)
              (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
              (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
              (from_source_lift_consts_source_lift_consts_lift_tree v)) ∧
        (lifts_alt_pre mode bound ren st v_1 →
            from_pair (from_list from_ast_ast_exp)
                (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
                (lifts_alt mode bound ren st v_1) =
              cv_lifts_alt (from_source_lift_consts_source_lift_consts_lift_mode mode)
                (from_mlstring_fmap from_unit bound) (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
                (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
                (from_list from_source_lift_consts_source_lift_consts_lift_tree v_1)) ∧
          (pes_alt_pre mode bound ren st v0 v_1 →
              from_pair (from_list (from_pair from_ast_ast_pat from_ast_ast_exp))
                  (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
                  (pes_alt mode bound ren st v0 v_1) =
                cv_pes_alt (from_source_lift_consts_source_lift_consts_lift_mode mode)
                  (from_mlstring_fmap from_unit bound) (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
                  (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
                  (from_list from_ast_ast_pat v0) (from_list from_source_lift_consts_source_lift_consts_lift_tree v_1)) ∧
            (funs_alt_pre bound ren st v0_1 v_1 →
              from_pair
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)))
                  (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
                  (funs_alt bound ren st v0_1 v_1) =
                cv_funs_alt (from_mlstring_fmap from_unit bound) (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
                  (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) st)
                  (from_list (from_pair from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v0_1)
                  (from_list from_source_lift_consts_source_lift_consts_lift_tree v_1)) := by replayed

/- HOL4: cv$Num ListLength_location = cv$Num 70 -/
theorem cv_ListLength_location_thm : cv.Num ListLength_location = cv.Num 70 := by replayed

/- HOL4: cv$Num (list_size_pair_size_lam_lam x_v) = cv_list_size_pair_size_lam_lam (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_list_size_pair_size_lam_lam_thm (x_v : List (Nat × Nat)) :
    cv.Num (list_size_pair_size_lam_lam x_v) = cv_list_size_pair_size_lam_lam (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: cv$Num (list_size_char_size x_v) = cv_list_size_char_size (from_list from_char x_v) -/
theorem cv_list_size_char_size_thm (x_v : List char) :
    cv.Num (list_size_char_size x_v) = cv_list_size_char_size (from_list from_char x_v) := by replayed

/- HOL4: from_list
    (from_pair
       (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))))
       (from_sptree_sptree_spt cv$Num)) (list_mapi_0_lam_lam_pair_CASE_ x_v y_next x_i) =
  cv_list_mapi_0_lam_lam_pair_CASE_
    (from_list
       (from_pair (from_list from_mlstring_mlstring_mlstring)
          (from_pair from_mlstring_mlstring_mlstring
             (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) x_v)
    (from_source_to_flat_source_to_flat_next_indices y_next) (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam_pair_CASE__thm (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) (y_next : next_indices) (x_i : Nat) :
    from_list
        (from_pair
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
            (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
          (from_sptree_sptree_spt cv.Num))
        (list_mapi_0_lam_lam_pair_CASE_ x_v y_next x_i) =
      cv_list_mapi_0_lam_lam_pair_CASE_
        (from_list
          (from_pair (from_list from_mlstring_mlstring_mlstring)
            (from_pair from_mlstring_mlstring_mlstring
              (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)))))
          x_v)
        (from_source_to_flat_source_to_flat_next_indices y_next) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv$Num) (list_mapi_0_lam_lam_pair_CASE__1 x_v x_i) =
  cv_list_mapi_0_lam_lam_pair_CASE__1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
    (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam_pair_CASE__1_thm (x_v : List (flatLang.pat × flatLang.exp)) (x_i : Nat) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv.Num) (list_mapi_0_lam_lam_pair_CASE__1 x_v x_i) =
      cv_list_mapi_0_lam_lam_pair_CASE__1
        (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (list_mapi_0_lam_lam__ x_v x_i) =
  cv_list_mapi_0_lam_lam__ (from_list cv$Num x_v) (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam___thm (x_v : List Nat) (x_i : Nat) :
    from_list (from_pair cv.Num cv.Num) (list_mapi_0_lam_lam__ x_v x_i) =
      cv_list_mapi_0_lam_lam__ (from_list cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp)
    (list_mapi_0_lam_lam___Op_None_ x_v y_v1 x_i) =
  cv_list_mapi_0_lam_lam___Op_None_ (from_list from_closLang_closLang_exp x_v) (from_closLang_closLang_exp y_v1)
    (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam___Op_None__thm (x_v : List closLang.exp) (y_v1 : closLang.exp) (x_i : Nat) :
    from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp)
        (list_mapi_0_lam_lam___Op_None_ x_v y_v1 x_i) =
      cv_list_mapi_0_lam_lam___Op_None_ (from_list from_closLang_closLang_exp x_v) (from_closLang_closLang_exp y_v1)
        (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)
    (list_mapi_0_lam_lam___App_El_C x_v y_v1 y_t x_i) =
  cv_list_mapi_0_lam_lam___App_El_C (from_list from_flatLang_flatLang_pat x_v) (from_flatLang_flatLang_exp y_v1)
    (from_backend_common_backend_common_tra y_t) (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam___App_El_C_thm (x_v : List flatLang.pat) (y_v1 : flatLang.exp) (y_t : tra) (x_i : Nat) :
    from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)
        (list_mapi_0_lam_lam___App_El_C x_v y_v1 y_t x_i) =
      cv_list_mapi_0_lam_lam___App_El_C (from_list from_flatLang_flatLang_pat x_v) (from_flatLang_flatLang_exp y_v1)
        (from_backend_common_backend_common_tra y_t) (cv.Num x_i) := by replayed

/- HOL4: b2c (lift_now mode bound t) =
  cv_lift_now (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap f_a bound)
    (from_source_lift_consts_source_lift_consts_lift_tree t) -/
theorem cv_lift_now_thm {α : Type} [Nonempty α] (mode : lift_mode) (bound : fmap mlstring α) (t : lift_tree) (f_a : α → cv) :
    b2c (lift_now mode bound t) =
      cv_lift_now (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap f_a bound)
        (from_source_lift_consts_source_lift_consts_lift_tree t) := by replayed

/- HOL4: from_pair from_ast_ast_exp (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
    (lift_finish b r) =
  cv_lift_finish (b2c b)
    (from_pair from_ast_ast_exp
       (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit))) r) -/
theorem cv_lift_finish_thm (b : Prop) (r : ast.exp × Nat × List dec × fmap mlstring Unit) :
    from_pair from_ast_ast_exp (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
        (lift_finish b r) =
      cv_lift_finish (b2c b)
        (from_pair from_ast_ast_exp
          (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit))) r) := by replayed

/- HOL4: (known_alt_pre inl_factor inl_max v vs g ⇒
   from_pair (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx)
     (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known_alt inl_factor inl_max v vs g) =
   cv_known_alt (cv$Num inl_factor) (cv$Num inl_max) (from_closLang_closLang_exp v)
     (from_list from_clos_known_clos_known_val_approx vs)
     (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g)) ∧
  (known_alts_pre inl_factor inl_max v vs g ⇒
   from_pair (from_list (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx))
     (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known_alts inl_factor inl_max v vs g) =
   cv_known_alts (cv$Num inl_factor) (cv$Num inl_max) (from_list from_closLang_closLang_exp v)
     (from_list from_clos_known_clos_known_val_approx vs)
     (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g)) ∧
  (known_let_alts_pre v1 v2 v3 v4 v5 v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (known_let_alts v1 v2 v3 v4 v5 v) =
   cv_known_let_alts (from_list from_clos_known_clos_known_val_approx v1)
     (from_list from_clos_known_clos_known_val_approx v2) (cv$Num v3) (cv$Num v4)
     (from_sptree_sptree_spt from_clos_known_clos_known_val_approx v5)
     (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_known_alt_thm (inl_factor : Nat) (inl_max : Nat) (v : closLang.exp) (vs : List val_approx) (g : spt val_approx) :
    ∀ (v_1 : List closLang.exp) (v1 v2 : List val_approx) (v3 v4 : Nat) (v5 : spt val_approx)
      (v_2 : List (Nat × closLang.exp)),
      (known_alt_pre inl_factor inl_max v vs g →
          from_pair (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx)
              (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known_alt inl_factor inl_max v vs g) =
            cv_known_alt (cv.Num inl_factor) (cv.Num inl_max) (from_closLang_closLang_exp v)
              (from_list from_clos_known_clos_known_val_approx vs)
              (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g)) ∧
        (known_alts_pre inl_factor inl_max v_1 vs g →
            from_pair (from_list (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx))
                (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known_alts inl_factor inl_max v_1 vs g) =
              cv_known_alts (cv.Num inl_factor) (cv.Num inl_max) (from_list from_closLang_closLang_exp v_1)
                (from_list from_clos_known_clos_known_val_approx vs)
                (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g)) ∧
          (known_let_alts_pre v1 v2 v3 v4 v5 v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (known_let_alts v1 v2 v3 v4 v5 v_2) =
              cv_known_let_alts (from_list from_clos_known_clos_known_val_approx v1)
                (from_list from_clos_known_clos_known_val_approx v2) (cv.Num v3) (cv.Num v4)
                (from_sptree_sptree_spt from_clos_known_clos_known_val_approx v5)
                (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: jsonLang_num_to_hex_digit_pre n ⇒ from_list from_char (num_to_hex_digit n) = cv_jsonLang_num_to_hex_digit (cv$Num n) -/
theorem cv_jsonLang_num_to_hex_digit_thm (n : Nat) :
    jsonLang_num_to_hex_digit_pre n → from_list from_char (num_to_hex_digit n) = cv_jsonLang_num_to_hex_digit (cv.Num n) := by replayed

/- HOL4: (intro_multi_alt_pre v0 max_app v ⇒
   from_closLang_closLang_exp (intro_multi_alt v0 max_app v) =
   cv_intro_multi_alt (cv$Num v0) (cv$Num max_app) (from_closLang_closLang_exp v)) ∧
  (intro_multis_alt_pre v0 max_app v ⇒
   from_list from_closLang_closLang_exp (intro_multis_alt v0 max_app v) =
   cv_intro_multis_alt (cv$Num v0) (cv$Num max_app) (from_list from_closLang_closLang_exp v)) ∧
  (intro_multi_collect_alt_pre v0 max_app v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (intro_multi_collect_alt v0 max_app v) =
   cv_intro_multi_collect_alt (cv$Num v0) (cv$Num max_app) (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_intro_multi_alt_thm (v0 : Nat) (max_app : Nat) (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (v_2 : List (Nat × closLang.exp)),
      (intro_multi_alt_pre v0 max_app v →
          from_closLang_closLang_exp (intro_multi_alt v0 max_app v) =
            cv_intro_multi_alt (cv.Num v0) (cv.Num max_app) (from_closLang_closLang_exp v)) ∧
        (intro_multis_alt_pre v0 max_app v_1 →
            from_list from_closLang_closLang_exp (intro_multis_alt v0 max_app v_1) =
              cv_intro_multis_alt (cv.Num v0) (cv.Num max_app) (from_list from_closLang_closLang_exp v_1)) ∧
          (intro_multi_collect_alt_pre v0 max_app v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (intro_multi_collect_alt v0 max_app v_2) =
              cv_intro_multi_collect_alt (cv.Num v0) (cv.Num max_app)
                (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_int (ABS n) = cv_integer_ABS (from_int n) -/
theorem cv_integer_ABS_thm (n : Int) : from_int (ABS n) = cv_integer_ABS (from_int n) := by replayed

/- HOL4: cv$Num InitGlobals_max = cv$Num 10000 -/
theorem cv_InitGlobals_max_thm : cv.Num InitGlobals_max = cv.Num 10000 := by replayed

/- HOL4: cv$Num InitGlobals_location = cv$Num 69 -/
theorem cv_InitGlobals_location_thm : cv.Num InitGlobals_location = cv.Num 69 := by replayed

/- HOL4: (get_size_sc_aux_alt_pre n v ⇒
   cv$Num (get_size_sc_aux_alt n v) = cv_get_size_sc_aux_alt (cv$Num n) (from_closLang_closLang_exp v)) ∧
  (get_size_sc_aux_alts_pre n v ⇒
   cv$Num (get_size_sc_aux_alts n v) = cv_get_size_sc_aux_alts (cv$Num n) (from_list from_closLang_closLang_exp v)) -/
theorem cv_get_size_sc_aux_alt_thm (n : Nat) (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp),
      (get_size_sc_aux_alt_pre n v →
          cv.Num (get_size_sc_aux_alt n v) = cv_get_size_sc_aux_alt (cv.Num n) (from_closLang_closLang_exp v)) ∧
        (get_size_sc_aux_alts_pre n v_1 →
          cv.Num (get_size_sc_aux_alts n v_1) =
            cv_get_size_sc_aux_alts (cv.Num n) (from_list from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: from_list from_bvi_bvi_exp (genlist_0_Var x_v x_i) = cv_genlist_0_Var (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_Var_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvi_bvi_exp (genlist_0_Var x_v x_i) = cv_genlist_0_Var (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (genlist_0_Var_LENGTH x_v y_t x_i) =
  cv_genlist_0_Var_LENGTH (cv$Num x_v) (from_backend_common_backend_common_tra y_t) (cv$Num x_i) -/
theorem cv_genlist_0_Var_LENGTH_thm (x_v : Nat) (y_t : tra) (x_i : Nat) :
    from_list from_closLang_closLang_exp (genlist_0_Var_LENGTH x_v y_t x_i) =
      cv_genlist_0_Var_LENGTH (cv.Num x_v) (from_backend_common_backend_common_tra y_t) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_Var_LENGTH_1 x_v x_i) = cv_genlist_0_Var_LENGTH_1 (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_Var_LENGTH_1_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_Var_LENGTH_1 x_v x_i) = cv_genlist_0_Var_LENGTH_1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvi_bvi_exp (genlist_0_lam_Var x_v x_i) = cv_genlist_0_lam_Var (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Var_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvi_bvi_exp (genlist_0_lam_Var x_v x_i) = cv_genlist_0_lam_Var (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Var_______2___1 x_v y_x_i y_y_n x_i) =
  cv_genlist_0_lam_Var_______2___1 (cv$Num x_v) (cv$Num y_x_i) (cv$Num y_y_n) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Var_______2___1_thm (x_v : Nat) (y_x_i : Nat) (y_y_n : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Var_______2___1 x_v y_x_i y_y_n x_i) =
      cv_genlist_0_lam_Var_______2___1 (cv.Num x_v) (cv.Num y_x_i) (cv.Num y_y_n) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Var___3__ x_v x_i) = cv_genlist_0_lam_Var___3__ (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Var___3___thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Var___3__ x_v x_i) = cv_genlist_0_lam_Var___3__ (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Var___2___1 x_v x_i) =
  cv_genlist_0_lam_Var___2___1 (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Var___2___1_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Var___2___1 x_v x_i) =
      cv_genlist_0_lam_Var___2___1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Var___1___1 x_v x_i) =
  cv_genlist_0_lam_Var___1___1 (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Var___1___1_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Var___1___1 x_v x_i) =
      cv_genlist_0_lam_Var___1___1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA x_v y_prev_args y_total_args x_i) =
  cv_genlist_0_lam_Op_BlockOp_ElemA (cv$Num x_v) (cv$Num y_prev_args) (cv$Num y_total_args) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Op_BlockOp_ElemA_thm (x_v : Nat) (y_prev_args : Nat) (y_total_args : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA x_v y_prev_args y_total_args x_i) =
      cv_genlist_0_lam_Op_BlockOp_ElemA (cv.Num x_v) (cv.Num y_prev_args) (cv.Num y_total_args) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA_2 x_v x_i) =
  cv_genlist_0_lam_Op_BlockOp_ElemA_2 (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Op_BlockOp_ElemA_2_thm (x_v : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA_2 x_v x_i) =
      cv_genlist_0_lam_Op_BlockOp_ElemA_2 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA_1 x_v y_cl x_i) =
  cv_genlist_0_lam_Op_BlockOp_ElemA_1 (cv$Num x_v) (from_bvl_bvl_exp y_cl) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Op_BlockOp_ElemA_1_thm (x_v : Nat) (y_cl : bvl.exp) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_ElemA_1 x_v y_cl x_i) =
      cv_genlist_0_lam_Op_BlockOp_ElemA_1 (cv.Num x_v) (from_bvl_bvl_exp y_cl) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_Cons_ x_v y_max_app x_i) =
  cv_genlist_0_lam_Op_BlockOp_Cons_ (cv$Num x_v) (cv$Num y_max_app) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Op_BlockOp_Cons__thm (x_v : Nat) (y_max_app : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Op_BlockOp_Cons_ x_v y_max_app x_i) =
      cv_genlist_0_lam_Op_BlockOp_Cons_ (cv.Num x_v) (cv.Num y_max_app) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_mk_label_partial x_v y_x_i y_y_max_app x_i) =
  cv_genlist_0_lam_mk_label_partial (cv$Num x_v) (cv$Num y_x_i) (cv$Num y_y_max_app) (cv$Num x_i) -/
theorem cv_genlist_0_lam_mk_label_partial_thm (x_v : Nat) (y_x_i : Nat) (y_y_max_app : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_mk_label_partial x_v y_x_i y_y_max_app x_i) =
      cv_genlist_0_lam_mk_label_partial (cv.Num x_v) (cv.Num y_x_i) (cv.Num y_y_max_app) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_LET_lam_option_C x_v y_v x_i) =
  cv_genlist_0_lam_LET_lam_option_C (cv$Num x_v) (from_list (from_pair cv$Num cv$Num) y_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_LET_lam_option_C_thm (x_v : Nat) (y_v : List (Nat × Nat)) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_LET_lam_option_C x_v y_v x_i) =
      cv_genlist_0_lam_LET_lam_option_C (cv.Num x_v) (from_list (from_pair cv.Num cv.Num) y_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (genlist_0_lam_Let_CONS_Call_NO x_v y_n x_i) =
  cv_genlist_0_lam_Let_CONS_Call_NO (cv$Num x_v) (cv$Num y_n) (cv$Num x_i) -/
theorem cv_genlist_0_lam_Let_CONS_Call_NO_thm (x_v : Nat) (y_n : Nat) (x_i : Nat) :
    from_list from_bvl_bvl_exp (genlist_0_lam_Let_CONS_Call_NO x_v y_n x_i) =
      cv_genlist_0_lam_Let_CONS_Call_NO (cv.Num x_v) (cv.Num y_n) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_list (from_pair cv$Num from_bvl_bvl_exp)) (genlist_0_lam_genlist_0_lam___ x_v x_i) =
  cv_genlist_0_lam_genlist_0_lam___ (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_genlist_0_lam____thm (x_v : Nat) (x_i : Nat) :
    from_list (from_list (from_pair cv.Num from_bvl_bvl_exp)) (genlist_0_lam_genlist_0_lam___ x_v x_i) =
      cv_genlist_0_lam_genlist_0_lam___ (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (genlist_0_lam_display_num_as_v x_v y_h x_i) =
  cv_genlist_0_lam_display_num_as_v (cv$Num x_v) (cv$Num y_h) (cv$Num x_i) -/
theorem cv_genlist_0_lam_display_num_as_v_thm (x_v : Nat) (y_h : Nat) (x_i : Nat) :
    from_list from_displayLang_displayLang_sExp (genlist_0_lam_display_num_as_v x_v y_h x_i) =
      cv_genlist_0_lam_display_num_as_v (cv.Num x_v) (cv.Num y_h) (cv.Num x_i) := by replayed

/- HOL4: from_list cv$Num (genlist_0_lam__ x_v y_v1 x_i) = cv_genlist_0_lam__ (cv$Num x_v) (cv$Num y_v1) (cv$Num x_i) -/
theorem cv_genlist_0_lam___thm (x_v : Nat) (y_v1 : Nat) (x_i : Nat) :
    from_list cv.Num (genlist_0_lam__ x_v y_v1 x_i) = cv_genlist_0_lam__ (cv.Num x_v) (cv.Num y_v1) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair cv$Num from_bvl_bvl_exp) (genlist_0_lam_______1_generate x_v y_x_i x_i) =
  cv_genlist_0_lam_______1_generate (cv$Num x_v) (cv$Num y_x_i) (cv$Num x_i) -/
theorem cv_genlist_0_lam_______1_generate_thm (x_v : Nat) (y_x_i : Nat) (x_i : Nat) :
    from_list (from_pair cv.Num from_bvl_bvl_exp) (genlist_0_lam_______1_generate x_v y_x_i x_i) =
      cv_genlist_0_lam_______1_generate (cv.Num x_v) (cv.Num y_x_i) (cv.Num x_i) := by replayed

/- HOL4: from_list (from_pair cv$Num from_bvl_bvl_exp) (genlist_0_lam_____2_generate_g x_v y_max_app x_i) =
  cv_genlist_0_lam_____2_generate_g (cv$Num x_v) (cv$Num y_max_app) (cv$Num x_i) -/
theorem cv_genlist_0_lam_____2_generate_g_thm (x_v : Nat) (y_max_app : Nat) (x_i : Nat) :
    from_list (from_pair cv.Num from_bvl_bvl_exp) (genlist_0_lam_____2_generate_g x_v y_max_app x_i) =
      cv_genlist_0_lam_____2_generate_g (cv.Num x_v) (cv.Num y_max_app) (cv.Num x_i) := by replayed

/- HOL4: from_list cv$Num (genlist_0_I x_v x_i) = cv_genlist_0_I (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_I_thm (x_v : Nat) (x_i : Nat) :
    from_list cv.Num (genlist_0_I x_v x_i) = cv_genlist_0_I (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_mlstring_fmap from_mlstring_mlstring_mlstring (fupdate_pairs m v) =
  cv_fupdate_pairs (from_mlstring_fmap from_mlstring_mlstring_mlstring m)
    (from_list (from_pair from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v) -/
theorem cv_fupdate_pairs_thm (m : fmap mlstring mlstring) (v : List (mlstring × mlstring)) :
    from_mlstring_fmap from_mlstring_mlstring_mlstring (fupdate_pairs m v) =
      cv_fupdate_pairs (from_mlstring_fmap from_mlstring_mlstring_mlstring m)
        (from_list (from_pair from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) v) := by replayed

/- HOL4: from_bvl_bvl_exp (FUNPOW_Tick x_x x_v) = cv_FUNPOW_Tick (from_bvl_bvl_exp x_x) (cv$Num x_v) -/
theorem cv_FUNPOW_Tick_thm (x_x : bvl.exp) (x_v : Nat) :
    from_bvl_bvl_exp (FUNPOW_Tick x_x x_v) = cv_FUNPOW_Tick (from_bvl_bvl_exp x_x) (cv.Num x_v) := by replayed

/- HOL4: from_dataLang_dataLang_prog (FUNPOW_Seq_Tick x_x x_v) =
  cv_FUNPOW_Seq_Tick (from_dataLang_dataLang_prog x_x) (cv$Num x_v) -/
theorem cv_FUNPOW_Seq_Tick_thm (x_x : dataLang.prog) (x_v : Nat) :
    from_dataLang_dataLang_prog (FUNPOW_Seq_Tick x_x x_v) =
      cv_FUNPOW_Seq_Tick (from_dataLang_dataLang_prog x_x) (cv.Num x_v) := by replayed

/- HOL4: from_list f_a (fun_params v) = cv_fun_params (from_list (from_pair f_b (from_pair f_a from_ast_ast_exp)) v) -/
theorem cv_fun_params_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (v : List (β × α × ast.exp)) (f_b : β → cv) :
    from_list f_a (fun_params v) = cv_fun_params (from_list (from_pair f_b (from_pair f_a from_ast_ast_exp)) v) := by replayed

/- HOL4: from_list f_a (fun_names v) = cv_fun_names (from_list (from_pair f_a (from_pair f_b from_ast_ast_exp)) v) -/
theorem cv_fun_names_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (v : List (α × β × ast.exp)) (f_b : β → cv) :
    from_list f_a (fun_names v) = cv_fun_names (from_list (from_pair f_a (from_pair f_b from_ast_ast_exp)) v) := by replayed

/- HOL4: from_list (from_pair f_a f_b) (fun_heads v) =
  cv_fun_heads (from_list (from_pair f_a (from_pair f_b from_ast_ast_exp)) v) -/
theorem cv_fun_heads_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (v : List (α × β × ast.exp)) :
    from_list (from_pair f_a f_b) (fun_heads v) =
      cv_fun_heads (from_list (from_pair f_a (from_pair f_b from_ast_ast_exp)) v) := by replayed

/- HOL4: cv$Num FromListByte_location = cv$Num 71 -/
theorem cv_FromListByte_location_thm : cv.Num FromListByte_location = cv.Num 71 := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_id locals acc v) =
  cv_free_vars_id (from_list from_mlstring_mlstring_mlstring locals)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
    (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) -/
theorem cv_free_vars_id_thm (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : «namespace».id mlstring mlstring) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_id locals acc v) =
      cv_free_vars_id (from_list from_mlstring_mlstring_mlstring locals)
        (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
        (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: (free_vars_alt_pre locals acc v ⇒
   from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_alt locals acc v) =
   cv_free_vars_alt (from_list from_mlstring_mlstring_mlstring locals)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc) (from_ast_ast_exp v)) ∧
  (free_vars_alt_list_pre locals acc v ⇒
   from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_alt_list locals acc v) =
   cv_free_vars_alt_list (from_list from_mlstring_mlstring_mlstring locals)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc) (from_list from_ast_ast_exp v)) ∧
  (free_vars_alt_pes_pre locals acc v ⇒
   from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_alt_pes locals acc v) =
   cv_free_vars_alt_pes (from_list from_mlstring_mlstring_mlstring locals)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
     (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v)) ∧
  (free_vars_alt_funs_pre locals acc v ⇒
   from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_alt_funs locals acc v) =
   cv_free_vars_alt_funs (from_list from_mlstring_mlstring_mlstring locals)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
        v)) -/
theorem cv_free_vars_alt_thm (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      (free_vars_alt_pre locals acc v →
          from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_alt locals acc v) =
            cv_free_vars_alt (from_list from_mlstring_mlstring_mlstring locals)
              (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc) (from_ast_ast_exp v)) ∧
        (free_vars_alt_list_pre locals acc v_1 →
            from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names
                (free_vars_alt_list locals acc v_1) =
              cv_free_vars_alt_list (from_list from_mlstring_mlstring_mlstring locals)
                (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
                (from_list from_ast_ast_exp v_1)) ∧
          (free_vars_alt_pes_pre locals acc v_2 →
              from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names
                  (free_vars_alt_pes locals acc v_2) =
                cv_free_vars_alt_pes (from_list from_mlstring_mlstring_mlstring locals)
                  (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
                  (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2)) ∧
            (free_vars_alt_funs_pre locals acc v_3 →
              from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names
                  (free_vars_alt_funs locals acc v_3) =
                cv_free_vars_alt_funs (from_list from_mlstring_mlstring_mlstring locals)
                  (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                    v_3)) := by replayed

/- HOL4: (free_alt_pre v ⇒
   from_pair from_closLang_closLang_exp from_db_vars_db_vars_db_var_set (free_alt v) =
   cv_free_alt (from_closLang_closLang_exp v)) ∧
  (free_alts_pre v ⇒
   from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (free_alts v) =
   cv_free_alts (from_list from_closLang_closLang_exp v)) ∧
  (free_let_alts_pre m v ⇒
   from_list (from_pair (from_pair cv$Num from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set)
     (free_let_alts m v) = cv_free_let_alts (cv$Num m) (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_free_alt_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (m : Nat) (v_2 : List (Nat × closLang.exp)),
      (free_alt_pre v →
          from_pair from_closLang_closLang_exp from_db_vars_db_vars_db_var_set (free_alt v) =
            cv_free_alt (from_closLang_closLang_exp v)) ∧
        (free_alts_pre v_1 →
            from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (free_alts v_1) =
              cv_free_alts (from_list from_closLang_closLang_exp v_1)) ∧
          (free_let_alts_pre m v_2 →
            from_list (from_pair (from_pair cv.Num from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set)
                (free_let_alts m v_2) =
              cv_free_let_alts (cv.Num m) (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_flatLang_flatLang_exp (FOLDR_Let_None_NONE_App_None_S x_v x_e) =
  cv_FOLDR_Let_None_NONE_App_None_S (from_list from_flatLang_flatLang_exp x_v) (from_flatLang_flatLang_exp x_e) -/
theorem cv_FOLDR_Let_None_NONE_App_None_S_thm (x_v : List flatLang.exp) (x_e : flatLang.exp) :
    from_flatLang_flatLang_exp (FOLDR_Let_None_NONE_App_None_S x_v x_e) =
      cv_FOLDR_Let_None_NONE_App_None_S (from_list from_flatLang_flatLang_exp x_v) (from_flatLang_flatLang_exp x_e) := by replayed

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c (FOLDR_lam_lam_pair_CASE_lam_la x_v x_e) =
  cv_FOLDR_lam_lam_pair_CASE_lam_la (from_list (from_pair f_b f_c) x_v)
    (from_namespace_namespace_namespace f_a f_b f_c x_e) -/
theorem cv_FOLDR_lam_lam_pair_CASE_lam_la_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (x_v : List (β × γ)) (x_e : «namespace».namespace α β γ) :
    from_namespace_namespace_namespace f_a f_b f_c (FOLDR_lam_lam_pair_CASE_lam_la x_v x_e) =
      cv_FOLDR_lam_lam_pair_CASE_lam_la (from_list (from_pair f_b f_c) x_v)
        (from_namespace_namespace_namespace f_a f_b f_c x_e) := by replayed

/- HOL4: from_flatLang_flatLang_exp (FOLDR_lam_lam_Let_SOME_SND_FST x_v x_e y_v2 y_v1) =
  cv_FOLDR_lam_lam_Let_SOME_SND_FST
    (from_list
       (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp))) x_v)
    (from_flatLang_flatLang_exp x_e) (from_flatLang_flatLang_exp y_v2) (from_backend_common_backend_common_tra y_v1) -/
theorem cv_FOLDR_lam_lam_Let_SOME_SND_FST_thm (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) (x_e : flatLang.exp) (y_v2 : flatLang.exp) (y_v1 : tra) :
    from_flatLang_flatLang_exp (FOLDR_lam_lam_Let_SOME_SND_FST x_v x_e y_v2 y_v1) =
      cv_FOLDR_lam_lam_Let_SOME_SND_FST
        (from_list
          (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
            (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
          x_v)
        (from_flatLang_flatLang_exp x_e) (from_flatLang_flatLang_exp y_v2) (from_backend_common_backend_common_tra y_v1) := by replayed

/- HOL4: from_db_vars_db_vars_db_var_set (FOLDL_lam_lam_Union_Var_Empty x_v x_e) =
  cv_FOLDL_lam_lam_Union_Var_Empty (from_list cv$Num x_v) (from_db_vars_db_vars_db_var_set x_e) -/
theorem cv_FOLDL_lam_lam_Union_Var_Empty_thm (x_v : List Nat) (x_e : db_var_set) :
    from_db_vars_db_vars_db_var_set (FOLDL_lam_lam_Union_Var_Empty x_v x_e) =
      cv_FOLDL_lam_lam_Union_Var_Empty (from_list cv.Num x_v) (from_db_vars_db_vars_db_var_set x_e) := by replayed

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))
    (FOLDL_lam_lam_pair_CASE_lam_la x_v x_e) =
  cv_FOLDL_lam_lam_pair_CASE_lam_la'
    (from_list
       (from_pair
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
             (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))))
          (from_sptree_sptree_spt cv$Num)) x_v)
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_e) -/
theorem cv_FOLDL_lam_lam_pair_CASE_lam_la'_thm (x_v : List («namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) × spt Nat)) (x_e : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat)))) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))))
        (FOLDL_lam_lam_pair_CASE_lam_la x_v x_e) =
      cv_FOLDL_lam_lam_pair_CASE_lam_la'
        (from_list
          (from_pair
            (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
              (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
            (from_sptree_sptree_spt cv.Num))
          x_v)
        (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
          (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_e) := by replayed

/- HOL4: from_flatLang_flatLang_exp (SmartIf t e p q) =
  cv_flatLang_SmartIf (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp e)
    (from_flatLang_flatLang_exp p) (from_flatLang_flatLang_exp q) -/
theorem cv_flatLang_SmartIf_thm (t : tra) (e : flatLang.exp) (p : flatLang.exp) (q : flatLang.exp) :
    from_flatLang_flatLang_exp (SmartIf t e p q) =
      cv_flatLang_SmartIf (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp e)
        (from_flatLang_flatLang_exp p) (from_flatLang_flatLang_exp q) := by replayed

/- HOL4: cv$Num (pat_size p) = cv_flatLang_pat_size (from_flatLang_flatLang_pat p) -/
theorem cv_flatLang_pat_size_thm (p : flatLang.pat) :
    cv.Num (pat_size p) = cv_flatLang_pat_size (from_flatLang_flatLang_pat p) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (pat_bindings v) = cv_flatLang_pat_bindings (from_flatLang_flatLang_pat v) ∧
  from_list from_mlstring_mlstring_mlstring (pats_bindings v) =
  cv_flatLang_pats_bindings (from_list from_flatLang_flatLang_pat v) -/
theorem cv_flatLang_pat_bindings_thm (v : flatLang.pat) :
    ∀ (v_1 : List flatLang.pat),
      from_list from_mlstring_mlstring_mlstring (flatLang.pat_bindings v) =
          cv_flatLang_pat_bindings (from_flatLang_flatLang_pat v) ∧
        from_list from_mlstring_mlstring_mlstring (flatLang.pats_bindings v_1) =
          cv_flatLang_pats_bindings (from_list from_flatLang_flatLang_pat v_1) := by replayed

/- HOL4: cv$Num (encode_ctor_tag tag ty) = cv_flatLang_encode_ctor_tag (cv$Num tag) (from_option cv$Num ty) -/
theorem cv_flatLang_encode_ctor_tag_thm (tag : Nat) (ty : Option Nat) :
    cv.Num (encode_ctor_tag tag ty) = cv_flatLang_encode_ctor_tag (cv.Num tag) (from_option cv.Num ty) := by replayed

/- HOL4: from_flatLang_flatLang_exp (Bool t b) = cv_flatLang_Bool (from_backend_common_backend_common_tra t) (b2c b) -/
theorem cv_flatLang_Bool_thm (t : tra) (b : Prop) :
    from_flatLang_flatLang_exp (flatLang.Bool t b) = cv_flatLang_Bool (from_backend_common_backend_common_tra t) (b2c b) := by replayed

/- HOL4: from_closLang_closLang_exp (SmartCons t tag xs) =
  cv_flat_to_clos_SmartCons (from_backend_common_backend_common_tra t) (cv$Num tag)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_SmartCons_thm (t : tra) (tag : Nat) (xs : List closLang.exp) :
    from_closLang_closLang_exp (SmartCons t tag xs) =
      cv_flat_to_clos_SmartCons (from_backend_common_backend_common_tra t) (cv.Num tag)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (join_strings x y) =
  cv_flat_to_clos_join_strings (from_mlstring_mlstring_mlstring x) (from_mlstring_mlstring_mlstring y) -/
theorem cv_flat_to_clos_join_strings_thm (x : mlstring) (y : mlstring) :
    from_mlstring_mlstring_mlstring (join_strings x y) =
      cv_flat_to_clos_join_strings (from_mlstring_mlstring_mlstring x) (from_mlstring_mlstring_mlstring y) := by replayed

/- HOL4: from_option (from_pair from_mlstring_mlstring_mlstring f_a) (dest_pat v) =
  cv_flat_to_clos_dest_pat (from_list (from_pair from_flatLang_flatLang_pat f_a) v) -/
theorem cv_flat_to_clos_dest_pat_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (flatLang.pat × α)) :
    from_option (from_pair from_mlstring_mlstring_mlstring f_a) (dest_pat v) =
      cv_flat_to_clos_dest_pat (from_list (from_pair from_flatLang_flatLang_pat f_a) v) := by replayed

/- HOL4: from_option from_flatLang_flatLang_exp (dest_nop op e) =
  cv_flat_to_clos_dest_nop (from_flatLang_flatLang_op op) (from_list from_flatLang_flatLang_exp e) -/
theorem cv_flat_to_clos_dest_nop_thm (op : flatLang.op) (e : List flatLang.exp) :
    from_option from_flatLang_flatLang_exp (dest_nop op e) =
      cv_flat_to_clos_dest_nop (from_flatLang_flatLang_op op) (from_list from_flatLang_flatLang_exp e) := by replayed

/- HOL4: from_option (from_list from_closLang_closLang_const) (dest_Constants v) =
  cv_flat_to_clos_dest_Constants (from_list from_closLang_closLang_exp v) -/
theorem cv_flat_to_clos_dest_Constants_thm (v : List closLang.exp) :
    from_option (from_list from_closLang_closLang_const) (dest_Constants v) =
      cv_flat_to_clos_dest_Constants (from_list from_closLang_closLang_exp v) := by replayed

/- HOL4: from_option from_closLang_closLang_const (dest_Constant v) =
  cv_flat_to_clos_dest_Constant (from_closLang_closLang_exp v) -/
theorem cv_flat_to_clos_dest_Constant_thm (v : closLang.exp) :
    from_option from_closLang_closLang_const (flat_to_clos.dest_Constant v) =
      cv_flat_to_clos_dest_Constant (from_closLang_closLang_exp v) := by replayed

/- HOL4: from_closLang_closLang_exp (CopyWord_checked t src_array alloc_new) =
  cv_flat_to_clos_CopyWord_checked (from_backend_common_backend_common_tra t) (b2c src_array) (b2c alloc_new) -/
theorem cv_flat_to_clos_CopyWord_checked_thm (t : tra) (src_array : Prop) (alloc_new : Prop) :
    from_closLang_closLang_exp (CopyWord_checked t src_array alloc_new) =
      cv_flat_to_clos_CopyWord_checked (from_backend_common_backend_common_tra t) (b2c src_array) (b2c alloc_new) := by replayed

/- HOL4: from_closLang_closLang_exp (CopyByteStr t) = cv_flat_to_clos_CopyByteStr (from_backend_common_backend_common_tra t) -/
theorem cv_flat_to_clos_CopyByteStr_thm (t : tra) :
    from_closLang_closLang_exp (CopyByteStr t) = cv_flat_to_clos_CopyByteStr (from_backend_common_backend_common_tra t) := by replayed

/- HOL4: from_closLang_closLang_exp (CopyByteAw8 t) = cv_flat_to_clos_CopyByteAw8 (from_backend_common_backend_common_tra t) -/
theorem cv_flat_to_clos_CopyByteAw8_thm (t : tra) :
    from_closLang_closLang_exp (CopyByteAw8 t) = cv_flat_to_clos_CopyByteAw8 (from_backend_common_backend_common_tra t) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_trunc_div t is_div k xs) =
  cv_flat_to_clos_compile_trunc_div (from_backend_common_backend_common_tra t) (b2c is_div) (cv$Num k)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_trunc_div_thm (t : tra) (is_div : Prop) (k : Nat) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_trunc_div t is_div k xs) =
      cv_flat_to_clos_compile_trunc_div (from_backend_common_backend_common_tra t) (b2c is_div) (cv.Num k)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (compile m xs) =
  cv_flat_to_clos_compile (from_list (from_option from_mlstring_mlstring_mlstring) m)
    (from_list from_flatLang_flatLang_exp xs) -/
theorem cv_flat_to_clos_compile_thm (m : List (Option mlstring)) (xs : List flatLang.exp) :
    from_list from_closLang_closLang_exp (flat_to_clos.compile m xs) =
      cv_flat_to_clos_compile (from_list (from_option from_mlstring_mlstring_mlstring) m)
        (from_list from_flatLang_flatLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_smallnum_test t test xs) =
  cv_flat_to_clos_compile_smallnum_test (from_backend_common_backend_common_tra t) (from_ast_ast_test test)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_smallnum_test_thm (t : tra) (test : ast.test) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_smallnum_test t test xs) =
      cv_flat_to_clos_compile_smallnum_test (from_backend_common_backend_common_tra t) (from_ast_ast_test test)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_smallnum_div t smallop xs) =
  cv_flat_to_clos_compile_smallnum_div (from_backend_common_backend_common_tra t)
    (from_backend_common_backend_common_smallnum_op smallop) (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_smallnum_div_thm (t : tra) (smallop : smallnum_op) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_smallnum_div t smallop xs) =
      cv_flat_to_clos_compile_smallnum_div (from_backend_common_backend_common_tra t)
        (from_backend_common_backend_common_smallnum_op smallop) (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_smallnum_arith t a xs) =
  cv_flat_to_clos_compile_smallnum_arith (from_backend_common_backend_common_tra t) (from_ast_ast_arith a)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_smallnum_arith_thm (t : tra) (a : ast.arith) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_smallnum_arith t a xs) =
      cv_flat_to_clos_compile_smallnum_arith (from_backend_common_backend_common_tra t) (from_ast_ast_arith a)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_sign_differs t k) =
  cv_flat_to_clos_compile_sign_differs (from_backend_common_backend_common_tra t) (cv$Num k) -/
theorem cv_flat_to_clos_compile_sign_differs_thm (t : tra) (k : Nat) :
    from_closLang_closLang_exp (compile_sign_differs t k) =
      cv_flat_to_clos_compile_sign_differs (from_backend_common_backend_common_tra t) (cv.Num k) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_shift t ws sh xs) =
  cv_flat_to_clos_compile_shift (from_backend_common_backend_common_tra t) (from_ast_ast_word_size ws)
    (from_ast_ast_shift sh) (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_shift_thm (t : tra) (ws : word_size) (sh : shift) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_shift t ws sh xs) =
      cv_flat_to_clos_compile_shift (from_backend_common_backend_common_tra t) (from_ast_ast_word_size ws)
        (from_ast_ast_shift sh) (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_scan t neq xs) =
  cv_flat_to_clos_compile_scan (from_backend_common_backend_common_tra t) (b2c neq)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_scan_thm (t : tra) (neq : Prop) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_scan t neq xs) =
      cv_flat_to_clos_compile_scan (from_backend_common_backend_common_tra t) (b2c neq)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_rem t k) =
  cv_flat_to_clos_compile_rem (from_backend_common_backend_common_tra t) (cv$Num k) -/
theorem cv_flat_to_clos_compile_rem_thm (t : tra) (k : Nat) :
    from_closLang_closLang_exp (compile_rem t k) =
      cv_flat_to_clos_compile_rem (from_backend_common_backend_common_tra t) (cv.Num k) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_quot t k) =
  cv_flat_to_clos_compile_quot (from_backend_common_backend_common_tra t) (cv$Num k) -/
theorem cv_flat_to_clos_compile_quot_thm (t : tra) (k : Nat) :
    from_closLang_closLang_exp (compile_quot t k) =
      cv_flat_to_clos_compile_quot (from_backend_common_backend_common_tra t) (cv.Num k) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (compile_prog xs) =
  cv_flat_to_clos_compile_prog (from_list from_flatLang_flatLang_exp xs) -/
theorem cv_flat_to_clos_compile_prog_thm (xs : List flatLang.exp) :
    from_list from_closLang_closLang_exp (flat_to_clos.compile_prog xs) =
      cv_flat_to_clos_compile_prog (from_list from_flatLang_flatLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_op t op xs) =
  cv_flat_to_clos_compile_op (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_op op)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_op_thm (t : tra) (op : flatLang.op) (xs : List closLang.exp) :
    from_closLang_closLang_exp (flat_to_clos.compile_op t op xs) =
      cv_flat_to_clos_compile_op (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_op op)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_lit t l) =
  cv_flat_to_clos_compile_lit (from_backend_common_backend_common_tra t) (from_ast_ast_lit l) -/
theorem cv_flat_to_clos_compile_lit_thm (t : tra) (l : ast.lit) :
    from_closLang_closLang_exp (compile_lit t l) =
      cv_flat_to_clos_compile_lit (from_backend_common_backend_common_tra t) (from_ast_ast_lit l) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (compile_decs v) =
  cv_flat_to_clos_compile_decs (from_list from_flatLang_flatLang_exp v) -/
theorem cv_flat_to_clos_compile_decs_thm (v : List flatLang.exp) :
    from_list from_closLang_closLang_exp (flat_to_clos.compile_decs v) =
      cv_flat_to_clos_compile_decs (from_list from_flatLang_flatLang_exp v) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_arith t a ty xs) =
  cv_flat_to_clos_compile_arith (from_backend_common_backend_common_tra t) (from_ast_ast_arith a)
    (from_ast_ast_prim_type ty) (from_list from_closLang_closLang_exp xs) -/
theorem cv_flat_to_clos_compile_arith_thm (t : tra) (a : ast.arith) (ty : prim_type) (xs : List closLang.exp) :
    from_closLang_closLang_exp (compile_arith t a ty xs) =
      cv_flat_to_clos_compile_arith (from_backend_common_backend_common_tra t) (from_ast_ast_arith a)
        (from_ast_ast_prim_type ty) (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: (flat_to_clos_compile_alts_pre m v ⇒
   from_list from_closLang_closLang_exp (flat_to_clos_compile_alts m v) =
   cv_flat_to_clos_compile_alts (from_list (from_option from_mlstring_mlstring_mlstring) m)
     (from_list from_flatLang_flatLang_exp v)) ∧
  (flat_to_clos_compile_alt_pre m v ⇒
   from_closLang_closLang_exp (flat_to_clos_compile_alt m v) =
   cv_flat_to_clos_compile_alt (from_list (from_option from_mlstring_mlstring_mlstring) m)
     (from_flatLang_flatLang_exp v)) ∧
  (flat_to_clos_compile_lets_alt_pre m v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (flat_to_clos_compile_lets_alt m v) =
   cv_flat_to_clos_compile_lets_alt (from_list (from_option from_mlstring_mlstring_mlstring) m)
     (from_list
        (from_pair from_mlstring_mlstring_mlstring
           (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp)) v)) -/
theorem cv_flat_to_clos_compile_alts_thm (m : List (Option mlstring)) (v : List flatLang.exp) :
    ∀ (v_1 : flatLang.exp) (v_2 : List (mlstring × mlstring × flatLang.exp)),
      (flat_to_clos_compile_alts_pre m v →
          from_list from_closLang_closLang_exp (flat_to_clos_compile_alts m v) =
            cv_flat_to_clos_compile_alts (from_list (from_option from_mlstring_mlstring_mlstring) m)
              (from_list from_flatLang_flatLang_exp v)) ∧
        (flat_to_clos_compile_alt_pre m v_1 →
            from_closLang_closLang_exp (flat_to_clos_compile_alt m v_1) =
              cv_flat_to_clos_compile_alt (from_list (from_option from_mlstring_mlstring_mlstring) m)
                (from_flatLang_flatLang_exp v_1)) ∧
          (flat_to_clos_compile_lets_alt_pre m v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (flat_to_clos_compile_lets_alt m v_2) =
              cv_flat_to_clos_compile_lets_alt (from_list (from_option from_mlstring_mlstring_mlstring) m)
                (from_list
                  (from_pair from_mlstring_mlstring_mlstring
                    (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                  v_2)) := by replayed

/- HOL4: from_flatLang_flatLang_exp (remove_ticks_exp v) = cv_flat_ticks_remove_ticks_exp (from_flatLang_flatLang_exp v) ∧
  from_list from_flatLang_flatLang_exp (remove_ticks_exps v) =
  cv_flat_ticks_remove_ticks_exps (from_list from_flatLang_flatLang_exp v) ∧
  from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) (remove_ticks_pes v) =
  cv_flat_ticks_remove_ticks_pes (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v) ∧
  from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
    (remove_ticks_funs v) =
  cv_flat_ticks_remove_ticks_funs
    (from_list
       (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
       v) -/
theorem cv_flat_ticks_remove_ticks_exp_thm (v : flatLang.exp) :
    ∀ (v_1 : List flatLang.exp) (v_2 : List (flatLang.pat × flatLang.exp))
      (v_3 : List (mlstring × mlstring × flatLang.exp)),
      from_flatLang_flatLang_exp (flat_ticks.remove_ticks_exp v) =
          cv_flat_ticks_remove_ticks_exp (from_flatLang_flatLang_exp v) ∧
        from_list from_flatLang_flatLang_exp (flat_ticks.remove_ticks_exps v_1) =
            cv_flat_ticks_remove_ticks_exps (from_list from_flatLang_flatLang_exp v_1) ∧
          from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) (remove_ticks_pes v_2) =
              cv_flat_ticks_remove_ticks_pes
                (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v_2) ∧
            from_list
                (from_pair from_mlstring_mlstring_mlstring
                  (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                (remove_ticks_funs v_3) =
              cv_flat_ticks_remove_ticks_funs
                (from_list
                  (from_pair from_mlstring_mlstring_mlstring
                    (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                  v_3) := by replayed

/- HOL4: from_list from_flatLang_flatLang_exp (remove_ticks_decs ds) =
  cv_flat_ticks_remove_ticks_decs (from_list from_flatLang_flatLang_exp ds) -/
theorem cv_flat_ticks_remove_ticks_decs_thm (ds : List flatLang.exp) :
    from_list from_flatLang_flatLang_exp (remove_ticks_decs ds) =
      cv_flat_ticks_remove_ticks_decs (from_list from_flatLang_flatLang_exp ds) := by replayed

/- HOL4: cv$Num (sum_string_ords i str) = cv_flat_pattern_sum_string_ords (cv$Num i) (from_mlstring_mlstring_mlstring str) -/
theorem cv_flat_pattern_sum_string_ords_thm (i : Nat) (str : mlstring) :
    cv.Num (sum_string_ords i str) = cv_flat_pattern_sum_string_ords (cv.Num i) (from_mlstring_mlstring_mlstring str) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dGuard (simp_guard v) =
  cv_flat_pattern_simp_guard (from_pattern_semantics_pattern_semantics_dGuard v) -/
theorem cv_flat_pattern_simp_guard_thm (v : dGuard) :
    from_pattern_semantics_pattern_semantics_dGuard (simp_guard v) =
      cv_flat_pattern_simp_guard (from_pattern_semantics_pattern_semantics_dGuard v) := by replayed

/- HOL4: b2c (op_sets_globals v) = cv_flat_pattern_op_sets_globals (from_flatLang_flatLang_op v) -/
theorem cv_flat_pattern_op_sets_globals_thm (v : flatLang.op) :
    b2c (op_sets_globals v) = cv_flat_pattern_op_sets_globals (from_flatLang_flatLang_op v) := by replayed

/- HOL4: from_flatLang_flatLang_exp (naive_pattern_matches t v v0 dflt_x) =
  cv_flat_pattern_naive_pattern_matches (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
    (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v0) (from_flatLang_flatLang_exp dflt_x) -/
theorem cv_flat_pattern_naive_pattern_matches_thm (t : tra) (v : flatLang.exp) (v0 : List (flatLang.pat × flatLang.exp)) (dflt_x : flatLang.exp) :
    from_flatLang_flatLang_exp (naive_pattern_matches t v v0 dflt_x) =
      cv_flat_pattern_naive_pattern_matches (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
        (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v0)
        (from_flatLang_flatLang_exp dflt_x) := by replayed

/- HOL4: from_flatLang_flatLang_exp (naive_pattern_match t xs) =
  cv_flat_pattern_naive_pattern_match (from_backend_common_backend_common_tra t)
    (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) xs) -/
theorem cv_flat_pattern_naive_pattern_match_thm (t : tra) (xs : List (flatLang.pat × flatLang.exp)) :
    from_flatLang_flatLang_exp (naive_pattern_match t xs) =
      cv_flat_pattern_naive_pattern_match (from_backend_common_backend_common_tra t)
        (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) xs) := by replayed

/- HOL4: cv$Num (max_dec_name v) = cv_flat_pattern_max_dec_name (from_list from_mlstring_mlstring_mlstring v) -/
theorem cv_flat_pattern_max_dec_name_thm (v : List mlstring) :
    cv.Num (max_dec_name v) = cv_flat_pattern_max_dec_name (from_list from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_pat (encode_pat p) =
  cv_flat_pattern_encode_pat (from_flatLang_flatLang_pat p) -/
theorem cv_flat_pattern_encode_pat_thm (p : flatLang.pat) :
    from_pattern_semantics_pattern_semantics_pat (encode_pat p) =
      cv_flat_pattern_encode_pat (from_flatLang_flatLang_pat p) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (enc_num_to_name i) = cv_flat_pattern_enc_num_to_name (cv$Num i) -/
theorem cv_flat_pattern_enc_num_to_name_thm (i : Nat) :
    from_mlstring_mlstring_mlstring (enc_num_to_name i) = cv_flat_pattern_enc_num_to_name (cv.Num i) := by replayed

/- HOL4: from_list from_char (enc_num_to_name_aux i xs) =
  cv_flat_pattern_enc_num_to_name_aux (cv$Num i) (from_list from_char xs) -/
theorem cv_flat_pattern_enc_num_to_name_aux_thm (i : Nat) (xs : List char) :
    from_list from_char (enc_num_to_name_aux i xs) =
      cv_flat_pattern_enc_num_to_name_aux (cv.Num i) (from_list from_char xs) := by replayed

/- HOL4: from_flatLang_flatLang_exp (decode_test t v0 v) =
  cv_flat_pattern_decode_test (from_backend_common_backend_common_tra t)
    (from_pattern_semantics_pattern_semantics_dTest v0) (from_flatLang_flatLang_exp v) -/
theorem cv_flat_pattern_decode_test_thm (t : tra) (v0 : dTest) (v : flatLang.exp) :
    from_flatLang_flatLang_exp (decode_test t v0 v) =
      cv_flat_pattern_decode_test (from_backend_common_backend_common_tra t)
        (from_pattern_semantics_pattern_semantics_dTest v0) (from_flatLang_flatLang_exp v) := by replayed

/- HOL4: from_flatLang_flatLang_exp (decode_pos t v v0) =
  cv_flat_pattern_decode_pos (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
    (from_pattern_common_pattern_common_position v0) -/
theorem cv_flat_pattern_decode_pos_thm (t : tra) (v : flatLang.exp) (v0 : position) :
    from_flatLang_flatLang_exp (decode_pos t v v0) =
      cv_flat_pattern_decode_pos (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
        (from_pattern_common_pattern_common_position v0) := by replayed

/- HOL4: from_flatLang_flatLang_exp (decode_guard t v v0) =
  cv_flat_pattern_decode_guard (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
    (from_pattern_semantics_pattern_semantics_dGuard v0) -/
theorem cv_flat_pattern_decode_guard_thm (t : tra) (v : flatLang.exp) (v0 : dGuard) :
    from_flatLang_flatLang_exp (decode_guard t v v0) =
      cv_flat_pattern_decode_guard (from_backend_common_backend_common_tra t) (from_flatLang_flatLang_exp v)
        (from_pattern_semantics_pattern_semantics_dGuard v0) := by replayed

/- HOL4: from_flatLang_flatLang_exp (decode_dtree t br_spt v df v0) =
  cv_flat_pattern_decode_dtree (from_backend_common_backend_common_tra t)
    (from_sptree_sptree_spt from_flatLang_flatLang_exp br_spt) (from_flatLang_flatLang_exp v)
    (from_flatLang_flatLang_exp df) (from_pattern_semantics_pattern_semantics_dTree v0) -/
theorem cv_flat_pattern_decode_dtree_thm (t : tra) (br_spt : spt flatLang.exp) (v : flatLang.exp) (df : flatLang.exp) (v0 : dTree) :
    from_flatLang_flatLang_exp (decode_dtree t br_spt v df v0) =
      cv_flat_pattern_decode_dtree (from_backend_common_backend_common_tra t)
        (from_sptree_sptree_spt from_flatLang_flatLang_exp br_spt) (from_flatLang_flatLang_exp v)
        (from_flatLang_flatLang_exp df) (from_pattern_semantics_pattern_semantics_dTree v0) := by replayed

/- HOL4: flat_pattern_dec_name_to_num_pre name ⇒
  cv$Num (dec_name_to_num name) = cv_flat_pattern_dec_name_to_num (from_mlstring_mlstring_mlstring name) -/
theorem cv_flat_pattern_dec_name_to_num_thm (name : mlstring) :
    flat_pattern_dec_name_to_num_pre name →
      cv.Num (dec_name_to_num name) = cv_flat_pattern_dec_name_to_num (from_mlstring_mlstring_mlstring name) := by replayed

/- HOL4: from_flatLang_flatLang_exp (compile_pats cfg naive t i v default_x ps) =
  cv_flat_pattern_compile_pats (from_flat_pattern_flat_pattern_config cfg) (b2c naive)
    (from_backend_common_backend_common_tra t) (cv$Num i) (from_flatLang_flatLang_exp v)
    (from_flatLang_flatLang_exp default_x)
    (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) ps) -/
theorem cv_flat_pattern_compile_pats_thm (cfg : flat_pattern.config) (naive : Prop) (t : tra) (i : Nat) (v : flatLang.exp) (default_x : flatLang.exp) (ps : List (flatLang.pat × flatLang.exp)) :
    from_flatLang_flatLang_exp (compile_pats cfg naive t i v default_x ps) =
      cv_flat_pattern_compile_pats (from_flat_pattern_flat_pattern_config cfg) (b2c naive)
        (from_backend_common_backend_common_tra t) (cv.Num i) (from_flatLang_flatLang_exp v)
        (from_flatLang_flatLang_exp default_x)
        (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) ps) := by replayed

/- HOL4: from_flatLang_flatLang_exp (compile_pat_rhs t i v v0) =
  cv_flat_pattern_compile_pat_rhs (from_backend_common_backend_common_tra t) (cv$Num i) (from_flatLang_flatLang_exp v)
    (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp v0) -/
theorem cv_flat_pattern_compile_pat_rhs_thm (t : tra) (i : Nat) (v : flatLang.exp) (v0 : flatLang.pat × flatLang.exp) :
    from_flatLang_flatLang_exp (compile_pat_rhs t i v v0) =
      cv_flat_pattern_compile_pat_rhs (from_backend_common_backend_common_tra t) (cv.Num i) (from_flatLang_flatLang_exp v)
        (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp v0) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp (compile_pat_bindings t i m exp) =
  cv_flat_pattern_compile_pat_bindings (from_backend_common_backend_common_tra t) (cv$Num i)
    (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)) m)
    (from_flatLang_flatLang_exp exp) -/
theorem cv_flat_pattern_compile_pat_bindings_thm (t : tra) (i : Nat) (m : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp) :
    from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp (compile_pat_bindings t i m exp) =
      cv_flat_pattern_compile_pat_bindings (from_backend_common_backend_common_tra t) (cv.Num i)
        (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)) m)
        (from_flatLang_flatLang_exp exp) := by replayed

/- HOL4: from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp) (compile_exp cfg exp) =
  cv_flat_pattern_compile_exp (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp exp) -/
theorem cv_flat_pattern_compile_exp_thm (cfg : flat_pattern.config) (exp : flatLang.exp) :
    from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp) (flat_pattern.compile_exp cfg exp) =
      cv_flat_pattern_compile_exp (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp exp) := by replayed

/- HOL4: from_flatLang_flatLang_exp (compile_dec cfg exp) =
  cv_flat_pattern_compile_dec (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp exp) -/
theorem cv_flat_pattern_compile_dec_thm (cfg : flat_pattern.config) (exp : flatLang.exp) :
    from_flatLang_flatLang_exp (flat_pattern.compile_dec cfg exp) =
      cv_flat_pattern_compile_dec (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp exp) := by replayed

/- HOL4: from_list cv$Num (FILTER_lam_IS_SOME_lookup x_v y_fvs) =
  cv_FILTER_lam_IS_SOME_lookup (from_list cv$Num x_v) (from_sptree_sptree_spt f_a y_fvs) -/
theorem cv_FILTER_lam_IS_SOME_lookup_thm {α : Type} [Nonempty α] (x_v : List Nat) (y_fvs : spt α) (f_a : α → cv) :
    from_list cv.Num (FILTER_lam_IS_SOME_lookup x_v y_fvs) =
      cv_FILTER_lam_IS_SOME_lookup (from_list cv.Num x_v) (from_sptree_sptree_spt f_a y_fvs) := by replayed

/- HOL4: from_list
    (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
       (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)))
    (FILTER_lam_IS_SOME_lookup_FST_ x_v y_v) =
  cv_FILTER_lam_IS_SOME_lookup_FST_
    (from_list
       (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp))) x_v)
    (from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp y_v) -/
theorem cv_FILTER_lam_IS_SOME_lookup_FST__thm (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) (y_v : spt Unit × flatLang.exp) :
    from_list
        (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
        (FILTER_lam_IS_SOME_lookup_FST_ x_v y_v) =
      cv_FILTER_lam_IS_SOME_lookup_FST_
        (from_list
          (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
            (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
          x_v)
        (from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp y_v) := by replayed

/- HOL4: from_list cv$Num (FILTER_lam__ x_v y_v) = cv_FILTER_lam__ (from_list cv$Num x_v) (cv$Num y_v) -/
theorem cv_FILTER_lam___thm (x_v : List Nat) (y_v : Nat) :
    from_list cv.Num (FILTER_lam__ x_v y_v) = cv_FILTER_lam__ (from_list cv.Num x_v) (cv.Num y_v) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER_lam___is_const_row x_v) =
  cv_FILTER_lam___is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem cv_FILTER_lam___is_const_row_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (pattern_semantics.pat × α)) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER_lam___is_const_row x_v) =
      cv_FILTER_lam___is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER_is_const_row x_v) =
  cv_FILTER_is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem cv_FILTER_is_const_row_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (pattern_semantics.pat × α)) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER_is_const_row x_v) =
      cv_FILTER_is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: cv$Num false_tag = cv$Num 0 -/
theorem cv_false_tag_thm : cv.Num false_tag = cv.Num 0 := by replayed

/- HOL4: (exp_size_alt_pre v ⇒ cv$Num (exp_size_alt v) = cv_exp_size_alt (from_closLang_closLang_exp v)) ∧
  (exp_sizes_alt_pre v ⇒ cv$Num (exp_sizes_alt v) = cv_exp_sizes_alt (from_list from_closLang_closLang_exp v)) -/
theorem cv_exp_size_alt_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp),
      (exp_size_alt_pre v → cv.Num (exp_size_alt v) = cv_exp_size_alt (from_closLang_closLang_exp v)) ∧
        (exp_sizes_alt_pre v_1 → cv.Num (exp_sizes_alt v_1) = cv_exp_sizes_alt (from_list from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: b2c (EXISTS_total_pat_MAP_FST x_v) = cv_EXISTS_total_pat_MAP_FST (from_list from_ast_ast_pat x_v) -/
theorem cv_EXISTS_total_pat_MAP_FST_thm (x_v : List ast.pat) :
    b2c (EXISTS_total_pat_MAP_FST x_v) = cv_EXISTS_total_pat_MAP_FST (from_list from_ast_ast_pat x_v) := by replayed

/- HOL4: b2c (EXISTS_lam_pair_CASE_lam_lam_p x_v) =
  cv_EXISTS_lam_pair_CASE_lam_lam_p
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem cv_EXISTS_lam_pair_CASE_lam_lam_p_thm (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    b2c (EXISTS_lam_pair_CASE_lam_lam_p x_v) =
      cv_EXISTS_lam_pair_CASE_lam_lam_p
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
          x_v) := by replayed

/- HOL4: b2c (EXISTS_is_rec x_v y_loc) = cv_EXISTS_is_rec (from_list from_bvi_bvi_exp x_v) (cv$Num y_loc) -/
theorem cv_EXISTS_is_rec_thm (x_v : List bvi.exp) (y_loc : Nat) :
    b2c (EXISTS_is_rec x_v y_loc) = cv_EXISTS_is_rec (from_list from_bvi_bvi_exp x_v) (cv.Num y_loc) := by replayed

/- HOL4: b2c (EXISTS_is_Or_row x_v) =
  cv_EXISTS_is_Or_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem cv_EXISTS_is_Or_row_thm {α : Type} [Nonempty α] (x_v : List (pattern_semantics.pat × α)) (f_a : α → cv) :
    b2c (EXISTS_is_Or_row x_v) =
      cv_EXISTS_is_Or_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: b2c (EVERY_UNCURRY_lam_lam_pair_CAS x_v) =
  cv_EVERY_UNCURRY_lam_lam_pair_CAS
    (from_list (from_pair (from_pair cv$Num from_closLang_closLang_exp) from_closLang_closLang_exp) x_v) -/
theorem cv_EVERY_UNCURRY_lam_lam_pair_CAS_thm (x_v : List ((Nat × closLang.exp) × closLang.exp)) :
    b2c (EVERY_UNCURRY_lam_lam_pair_CAS x_v) =
      cv_EVERY_UNCURRY_lam_lam_pair_CAS
        (from_list (from_pair (from_pair cv.Num from_closLang_closLang_exp) from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: b2c (every_tree_value v) = cv_every_tree_value (from_list from_source_lift_consts_source_lift_consts_lift_tree v) -/
theorem cv_every_tree_value_thm (v : List lift_tree) :
    b2c (every_tree_value v) = cv_every_tree_value (from_list from_source_lift_consts_source_lift_consts_lift_tree v) := by replayed

/- HOL4: b2c (EVERY_pure x_v) = cv_EVERY_pure (from_list from_closLang_closLang_exp x_v) -/
theorem cv_EVERY_pure_thm (x_v : List closLang.exp) :
    b2c (EVERY_pure x_v) = cv_EVERY_pure (from_list from_closLang_closLang_exp x_v) := by replayed

/- HOL4: b2c (EVERY_pure_exp x_v y_m) = cv_EVERY_pure_exp (from_list from_bvi_bvi_exp x_v) (cv$Num y_m) -/
theorem cv_EVERY_pure_exp_thm (x_v : List bvi.exp) (y_m : Nat) :
    b2c (EVERY_pure_exp x_v y_m) = cv_EVERY_pure_exp (from_list from_bvi_bvi_exp x_v) (cv.Num y_m) := by replayed

/- HOL4: b2c (EVERY_lam_pair_CASE_lam_lam_pa x_v y_used) =
  cv_EVERY_lam_pair_CASE_lam_lam_pa
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       x_v) (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) -/
theorem cv_EVERY_lam_pair_CASE_lam_lam_pa_thm (x_v : List (mlstring × mlstring × ast.exp)) (y_used : fmap mlstring Unit × long_names) :
    b2c (EVERY_lam_pair_CASE_lam_lam_pa x_v y_used) =
      cv_EVERY_lam_pair_CASE_lam_lam_pa
        (from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) x_v)
        (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) := by replayed

/- HOL4: b2c (EVERY_lam___is_used_pat_bindin x_v y_used) =
  cv_EVERY_lam___is_used_pat_bindin (from_list from_mlstring_mlstring_mlstring x_v)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) -/
theorem cv_EVERY_lam___is_used_pat_bindin_thm (x_v : List mlstring) (y_used : fmap mlstring Unit × long_names) :
    b2c (EVERY_lam___is_used_pat_bindin x_v y_used) =
      cv_EVERY_lam___is_used_pat_bindin (from_list from_mlstring_mlstring_mlstring x_v)
        (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) := by replayed

/- HOL4: eq_pure_list_alt_pre v0 v ⇒
  from_misc_misc_app_list from_closLang_closLang_exp (eq_pure_list_alt v0 v) =
  cv_eq_pure_list_alt (cv$Num v0) (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) v) -/
theorem cv_eq_pure_list_alt_thm (v0 : Nat) (v : List (closLang.exp × closLang.exp)) :
    eq_pure_list_alt_pre v0 v →
      from_misc_misc_app_list from_closLang_closLang_exp (eq_pure_list_alt v0 v) =
        cv_eq_pure_list_alt (cv.Num v0) (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) v) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_pat (encode_pat_alt v) = cv_encode_pat_alt (from_flatLang_flatLang_pat v) ∧
  from_list from_pattern_semantics_pattern_semantics_pat (encode_pats_alt v) =
  cv_encode_pats_alt (from_list from_flatLang_flatLang_pat v) -/
theorem cv_encode_pat_alt_thm (v : flatLang.pat) :
    ∀ (v_1 : List flatLang.pat),
      from_pattern_semantics_pattern_semantics_pat (encode_pat_alt v) = cv_encode_pat_alt (from_flatLang_flatLang_pat v) ∧
        from_list from_pattern_semantics_pattern_semantics_pat (encode_pats_alt v_1) =
          cv_encode_pats_alt (from_list from_flatLang_flatLang_pat v_1) := by replayed

/- HOL4: cv$Num div_tag = cv$Num 2 -/
theorem cv_div_tag_thm : cv.Num div_tag = cv.Num 2 := by replayed

/- HOL4: from_mlsexp_mlsexp_str_tree (display_to_str_tree v) =
  cv_displayLang_display_to_str_tree (from_displayLang_displayLang_sExp v) ∧
  from_list from_mlsexp_mlsexp_str_tree (display_to_str_tree_list v) =
  cv_displayLang_display_to_str_tree_list (from_list from_displayLang_displayLang_sExp v) -/
theorem cv_displayLang_display_to_str_tree_thm (v : sExp) :
    ∀ (v_1 : List sExp),
      from_mlsexp_mlsexp_str_tree (display_to_str_tree v) =
          cv_displayLang_display_to_str_tree (from_displayLang_displayLang_sExp v) ∧
        from_list from_mlsexp_mlsexp_str_tree (display_to_str_tree_list v_1) =
          cv_displayLang_display_to_str_tree_list (from_list from_displayLang_displayLang_sExp v_1) := by replayed

/- HOL4: from_option from_closLang_closLang_const_part (dest_Op_Nil_dest_Constant x_x) =
  cv_dest_Op_Nil_dest_Constant (from_closLang_closLang_exp x_x) -/
theorem cv_dest_Op_Nil_dest_Constant_thm (x_x : closLang.exp) :
    from_option from_closLang_closLang_const_part (dest_Op_Nil_dest_Constant x_x) =
      cv_dest_Op_Nil_dest_Constant (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: from_option from_int (dest_Op_Nil_dest_Const x_x) = cv_dest_Op_Nil_dest_Const (from_closLang_closLang_exp x_x) -/
theorem cv_dest_Op_Nil_dest_Const_thm (x_x : closLang.exp) :
    from_option from_int (dest_Op_Nil_dest_Const x_x) = cv_dest_Op_Nil_dest_Const (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: from_option cv$Num (dest_Op_Nil_dest_Cons x_x) = cv_dest_Op_Nil_dest_Cons (from_closLang_closLang_exp x_x) -/
theorem cv_dest_Op_Nil_dest_Cons_thm (x_x : closLang.exp) :
    from_option cv.Num (dest_Op_Nil_dest_Cons x_x) = cv_dest_Op_Nil_dest_Cons (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: from_option (from_pair from_closLang_closLang_const_part (from_list from_closLang_closLang_exp))
    (dest_Op_dest_Constant x_v) = cv_dest_Op_dest_Constant (from_closLang_closLang_exp x_v) -/
theorem cv_dest_Op_dest_Constant_thm (x_v : closLang.exp) :
    from_option (from_pair from_closLang_closLang_const_part (from_list from_closLang_closLang_exp))
        (dest_Op_dest_Constant x_v) =
      cv_dest_Op_dest_Constant (from_closLang_closLang_exp x_v) := by replayed

/- HOL4: from_option (from_pair from_int (from_list from_closLang_closLang_exp)) (dest_Op_dest_Const x_v) =
  cv_dest_Op_dest_Const (from_closLang_closLang_exp x_v) -/
theorem cv_dest_Op_dest_Const_thm (x_v : closLang.exp) :
    from_option (from_pair from_int (from_list from_closLang_closLang_exp)) (dest_Op_dest_Const x_v) =
      cv_dest_Op_dest_Const (from_closLang_closLang_exp x_v) := by replayed

/- HOL4: from_option (from_pair cv$Num (from_list from_closLang_closLang_exp)) (dest_Op_dest_Cons x_v) =
  cv_dest_Op_dest_Cons (from_closLang_closLang_exp x_v) -/
theorem cv_dest_Op_dest_Cons_thm (x_v : closLang.exp) :
    from_option (from_pair cv.Num (from_list from_closLang_closLang_exp)) (dest_Op_dest_Cons x_v) =
      cv_dest_Op_dest_Cons (from_closLang_closLang_exp x_v) := by replayed

/- HOL4:  [.]
from_clos_known_clos_known_inliningDecision (decide_inline_alt c fapx app_lopt app_arity) =
  cv_decide_inline_alt (cv$Num c) (from_clos_known_clos_known_val_approx fapx) (from_option f_a app_lopt)
    (cv$Num app_arity) -/
theorem cv_decide_inline_alt_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (c : Nat) (fapx : val_approx) (app_lopt : Option α) (app_arity : Nat) :
    from_to f_a t_a →
      from_clos_known_clos_known_inliningDecision (decide_inline_alt c fapx app_lopt app_arity) =
        cv_decide_inline_alt (cv.Num c) (from_clos_known_clos_known_val_approx fapx) (from_option f_a app_lopt)
          (cv.Num app_arity) := by replayed

/- HOL4: from_list cv$Num (vars_to_list db) = cv_db_vars_vars_to_list (from_db_vars_db_vars_db_var_set db) -/
theorem cv_db_vars_vars_to_list_thm (db : db_var_set) :
    from_list cv.Num (vars_to_list db) = cv_db_vars_vars_to_list (from_db_vars_db_vars_db_var_set db) := by replayed

/- HOL4: from_db_vars_db_vars_db_var_set (vars_from_list vs) = cv_db_vars_vars_from_list (from_list cv$Num vs) -/
theorem cv_db_vars_vars_from_list_thm (vs : List Nat) :
    from_db_vars_db_vars_db_var_set (vars_from_list vs) = cv_db_vars_vars_from_list (from_list cv.Num vs) := by replayed

/- HOL4: from_db_vars_db_vars_db_var_set (mk_Union t1 t2) =
  cv_db_vars_mk_Union (from_db_vars_db_vars_db_var_set t1) (from_db_vars_db_vars_db_var_set t2) -/
theorem cv_db_vars_mk_Union_thm (t1 : db_var_set) (t2 : db_var_set) :
    from_db_vars_db_vars_db_var_set (mk_Union t1 t2) =
      cv_db_vars_mk_Union (from_db_vars_db_vars_db_var_set t1) (from_db_vars_db_vars_db_var_set t2) := by replayed

/- HOL4: from_db_vars_db_vars_db_var_set (list_mk_Union v) =
  cv_db_vars_list_mk_Union (from_list from_db_vars_db_vars_db_var_set v) -/
theorem cv_db_vars_list_mk_Union_thm (v : List db_var_set) :
    from_db_vars_db_vars_db_var_set (list_mk_Union v) =
      cv_db_vars_list_mk_Union (from_list from_db_vars_db_vars_db_var_set v) := by replayed

/- HOL4: b2c (has_var n v) = cv_db_vars_has_var (cv$Num n) (from_db_vars_db_vars_db_var_set v) -/
theorem cv_db_vars_has_var_thm (n : Nat) (v : db_var_set) :
    b2c (has_var n v) = cv_db_vars_has_var (cv.Num n) (from_db_vars_db_vars_db_var_set v) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (db_to_set db) = cv_db_vars_db_to_set (from_db_vars_db_vars_db_var_set db) -/
theorem cv_db_vars_db_to_set_thm (db : db_var_set) :
    from_sptree_sptree_spt from_unit (db_to_set db) = cv_db_vars_db_to_set (from_db_vars_db_vars_db_var_set db) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (db_to_set_acc n v s) =
  cv_db_vars_db_to_set_acc (cv$Num n) (from_db_vars_db_vars_db_var_set v) (from_sptree_sptree_spt from_unit s) -/
theorem cv_db_vars_db_to_set_acc_thm (n : Nat) (v : db_var_set) (s : spt Unit) :
    from_sptree_sptree_spt from_unit (db_to_set_acc n v s) =
      cv_db_vars_db_to_set_acc (cv.Num n) (from_db_vars_db_vars_db_var_set v) (from_sptree_sptree_spt from_unit s) := by replayed

/- HOL4: b2c (op_space_reset v) = cv_dataLang_op_space_reset (from_closLang_closLang_op v) -/
theorem cv_dataLang_op_space_reset_thm (v : closLang.op) :
    b2c (op_space_reset v) = cv_dataLang_op_space_reset (from_closLang_closLang_op v) := by replayed

/- HOL4: b2c (op_requires_names op) = cv_dataLang_op_requires_names (from_closLang_closLang_op op) -/
theorem cv_dataLang_op_requires_names_thm (op : closLang.op) :
    b2c (op_requires_names op) = cv_dataLang_op_requires_names (from_closLang_closLang_op op) := by replayed

/- HOL4: from_dataLang_dataLang_prog (mk_ticks n e) = cv_dataLang_mk_ticks (cv$Num n) (from_dataLang_dataLang_prog e) -/
theorem cv_dataLang_mk_ticks_thm (n : Nat) (e : dataLang.prog) :
    from_dataLang_dataLang_prog (mk_ticks n e) = cv_dataLang_mk_ticks (cv.Num n) (from_dataLang_dataLang_prog e) := by replayed

/- HOL4: from_sum from_dataLang_dataLang_prog
    (from_pair cv$Num (from_pair (from_sptree_sptree_spt from_unit) from_dataLang_dataLang_prog)) (space v) =
  cv_data_space_space (from_dataLang_dataLang_prog v) -/
theorem cv_data_space_space_thm (v : dataLang.prog) :
    from_sum from_dataLang_dataLang_prog
        (from_pair cv.Num (from_pair (from_sptree_sptree_spt from_unit) from_dataLang_dataLang_prog)) (space v) =
      cv_data_space_space (from_dataLang_dataLang_prog v) := by replayed

/- HOL4: from_dataLang_dataLang_prog (pMakeSpace v) =
  cv_data_space_pMakeSpace
    (from_sum from_dataLang_dataLang_prog
       (from_pair cv$Num (from_pair (from_sptree_sptree_spt from_unit) from_dataLang_dataLang_prog)) v) -/
theorem cv_data_space_pMakeSpace_thm (v : dataLang.prog ⊕ Nat × spt Unit × dataLang.prog) :
    from_dataLang_dataLang_prog (pMakeSpace v) =
      cv_data_space_pMakeSpace
        (from_sum from_dataLang_dataLang_prog
          (from_pair cv.Num (from_pair (from_sptree_sptree_spt from_unit) from_dataLang_dataLang_prog)) v) := by replayed

/- HOL4: cv$Num (part_space_req v) = cv_data_space_part_space_req (from_closLang_closLang_const_part v) -/
theorem cv_data_space_part_space_req_thm (v : const_part) :
    cv.Num (part_space_req v) = cv_data_space_part_space_req (from_closLang_closLang_const_part v) := by replayed

/- HOL4: cv$Num (op_space_req v l) = cv_data_space_op_space_req (from_closLang_closLang_op v) (cv$Num l) -/
theorem cv_data_space_op_space_req_thm (v : closLang.op) (l : Nat) :
    cv.Num (op_space_req v l) = cv_data_space_op_space_req (from_closLang_closLang_op v) (cv.Num l) := by replayed

/- HOL4: cv$Num (num_size n) = cv_data_space_num_size (cv$Num n) -/
theorem cv_data_space_num_size_thm (n : Nat) : cv.Num (num_size n) = cv_data_space_num_size (cv.Num n) := by replayed

/- HOL4: from_dataLang_dataLang_prog (compile c) = cv_data_space_compile (from_dataLang_dataLang_prog c) -/
theorem cv_data_space_compile_thm (c : dataLang.prog) :
    from_dataLang_dataLang_prog (data_space.compile c) = cv_data_space_compile (from_dataLang_dataLang_prog c) := by replayed

/- HOL4: from_dataLang_dataLang_prog (simp v c) =
  cv_data_simp_simp (from_dataLang_dataLang_prog v) (from_dataLang_dataLang_prog c) -/
theorem cv_data_simp_simp_thm (v : dataLang.prog) (c : dataLang.prog) :
    from_dataLang_dataLang_prog (simp v c) =
      cv_data_simp_simp (from_dataLang_dataLang_prog v) (from_dataLang_dataLang_prog c) := by replayed

/- HOL4: from_dataLang_dataLang_prog (pSeq c1 c2) =
  cv_data_simp_pSeq (from_dataLang_dataLang_prog c1) (from_dataLang_dataLang_prog c2) -/
theorem cv_data_simp_pSeq_thm (c1 : dataLang.prog) (c2 : dataLang.prog) :
    from_dataLang_dataLang_prog (pSeq c1 c2) =
      cv_data_simp_pSeq (from_dataLang_dataLang_prog c1) (from_dataLang_dataLang_prog c2) := by replayed

/- HOL4: cv$Num data_num_stubs = cv$Num 68 -/
theorem cv_data_num_stubs_thm : cv.Num data_num_stubs = cv.Num 68 := by replayed

/- HOL4: b2c (is_pure v) = cv_data_live_is_pure (from_closLang_closLang_op v) -/
theorem cv_data_live_is_pure_thm (v : closLang.op) :
    b2c (is_pure v) = cv_data_live_is_pure (from_closLang_closLang_op v) := by replayed

/- HOL4: data_live_compile_pre v live ⇒
  from_pair from_dataLang_dataLang_prog (from_sptree_sptree_spt from_unit) (compile v live) =
  cv_data_live_compile (from_dataLang_dataLang_prog v) (from_sptree_sptree_spt from_unit live) -/
theorem cv_data_live_compile_thm (v : dataLang.prog) (live : spt Unit) :
    data_live_compile_pre v live →
      from_pair from_dataLang_dataLang_prog (from_sptree_sptree_spt from_unit) (data_live.compile v live) =
        cv_data_live_compile (from_dataLang_dataLang_prog v) (from_sptree_sptree_spt from_unit live) := by replayed

/- HOL4: (contains_closures_alt_pre v ⇒ b2c (contains_closures_alt v) = cv_contains_closures_alt (from_closLang_closLang_exp v)) ∧
  (contains_closures_alts_pre v ⇒
   b2c (contains_closures_alts v) = cv_contains_closures_alts (from_list from_closLang_closLang_exp v)) -/
theorem cv_contains_closures_alt_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp),
      (contains_closures_alt_pre v →
          b2c (contains_closures_alt v) = cv_contains_closures_alt (from_closLang_closLang_exp v)) ∧
        (contains_closures_alts_pre v_1 →
          b2c (contains_closures_alts v_1) = cv_contains_closures_alts (from_list from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: (cons_measure_alt_pre x ⇒ cv$Num (cons_measure_alt x) = cv_cons_measure_alt (from_closLang_closLang_exp x)) ∧
  (cons_measures_alt_pre v ⇒
   cv$Num (cons_measures_alt v) = cv_cons_measures_alt (from_list from_closLang_closLang_exp v)) -/
theorem cv_cons_measure_alt_thm (x : closLang.exp) (v : List closLang.exp) :
    (cons_measure_alt_pre x → cv.Num (cons_measure_alt x) = cv_cons_measure_alt (from_closLang_closLang_exp x)) ∧
      (cons_measures_alt_pre v →
        cv.Num (cons_measures_alt v) = cv_cons_measures_alt (from_list from_closLang_closLang_exp v)) := by replayed

/- HOL4: cv$Num ConcatByte_location = cv$Num 74 -/
theorem cv_ConcatByte_location_thm : cv.Num ConcatByte_location = cv.Num 74 := by replayed

/- HOL4: from_closLang_closLang_exp (compile_unsafe_index_lam_compi x_xs y_v0 y_t x_t) =
  cv_compile_unsafe_index_lam_compi (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_arith y_v0)
    (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) -/
theorem cv_compile_unsafe_index_lam_compi_thm (x_xs : List closLang.exp) (y_v0 : ast.arith) (y_t : tra) (x_t : tra) :
    from_closLang_closLang_exp (compile_unsafe_index_lam_compi x_xs y_v0 y_t x_t) =
      cv_compile_unsafe_index_lam_compi (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_arith y_v0)
        (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_unsafe_index_lam_compi_2 x_xs y_v0 y_t x_t) =
  cv_compile_unsafe_index_lam_compi_2 (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_test y_v0)
    (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) -/
theorem cv_compile_unsafe_index_lam_compi_2_thm (x_xs : List closLang.exp) (y_v0 : test) (y_t : tra) (x_t : tra) :
    from_closLang_closLang_exp (compile_unsafe_index_lam_compi_2 x_xs y_v0 y_t x_t) =
      cv_compile_unsafe_index_lam_compi_2 (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_test y_v0)
        (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) := by replayed

/- HOL4: compile_pat_bindings_clocked_pre v0 v1 v2 v exp ⇒
  from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp (compile_pat_bindings_clocked v0 v1 v2 v exp) =
  cv_compile_pat_bindings_clocked (cv$Num v0) (from_backend_common_backend_common_tra v1) (cv$Num v2)
    (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)) v)
    (from_flatLang_flatLang_exp exp) -/
theorem cv_compile_pat_bindings_clocked_thm (v0 : Nat) (v1 : tra) (v2 : Nat) (v : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp) :
    compile_pat_bindings_clocked_pre v0 v1 v2 v exp →
      from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp
          (compile_pat_bindings_clocked v0 v1 v2 v exp) =
        cv_compile_pat_bindings_clocked (cv.Num v0) (from_backend_common_backend_common_tra v1) (cv.Num v2)
          (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)) v)
          (from_flatLang_flatLang_exp exp) := by replayed

/- HOL4: from_flatLang_flatLang_pat (compile_pat_alt env v) =
  cv_compile_pat_alt (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_pat v) ∧
  from_list from_flatLang_flatLang_pat (compile_pats_alt env v) =
  cv_compile_pats_alt (from_source_to_flat_source_to_flat_environment env) (from_list from_ast_ast_pat v) -/
theorem cv_compile_pat_alt_thm (env : environment) (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      from_flatLang_flatLang_pat (compile_pat_alt env v) =
          cv_compile_pat_alt (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_pat v) ∧
        from_list from_flatLang_flatLang_pat (compile_pats_alt env v_1) =
          cv_compile_pats_alt (from_source_to_flat_source_to_flat_environment env) (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: (compile_exp_alt_pre cfg v ⇒
   from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp) (compile_exp_alt cfg v) =
   cv_compile_exp_alt (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp v)) ∧
  (compile_exp_alts_alt_pre cfg v ⇒
   from_pair cv$Num (from_pair b2c (from_list from_flatLang_flatLang_exp)) (compile_exp_alts_alt cfg v) =
   cv_compile_exp_alts_alt (from_flat_pattern_flat_pattern_config cfg) (from_list from_flatLang_flatLang_exp v)) ∧
  (compile_letexps_alt_pre cfg v ⇒
   from_list
     (from_pair from_mlstring_mlstring_mlstring
        (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp))))
     (compile_letexps_alt cfg v) =
   cv_compile_letexps_alt (from_flat_pattern_flat_pattern_config cfg)
     (from_list
        (from_pair from_mlstring_mlstring_mlstring
           (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp)) v)) ∧
  (compile_match_alt_pre cfg v ⇒
   from_pair cv$Num (from_pair b2c (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)))
     (compile_match_alt cfg v) =
   cv_compile_match_alt (from_flat_pattern_flat_pattern_config cfg)
     (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v)) -/
theorem cv_compile_exp_alt_thm (cfg : flat_pattern.config) (v : flatLang.exp) :
    ∀ (v_1 : List flatLang.exp) (v_2 : List (mlstring × mlstring × flatLang.exp))
      (v_3 : List (flatLang.pat × flatLang.exp)),
      (compile_exp_alt_pre cfg v →
          from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp) (compile_exp_alt cfg v) =
            cv_compile_exp_alt (from_flat_pattern_flat_pattern_config cfg) (from_flatLang_flatLang_exp v)) ∧
        (compile_exp_alts_alt_pre cfg v_1 →
            from_pair cv.Num (from_pair b2c (from_list from_flatLang_flatLang_exp)) (compile_exp_alts_alt cfg v_1) =
              cv_compile_exp_alts_alt (from_flat_pattern_flat_pattern_config cfg)
                (from_list from_flatLang_flatLang_exp v_1)) ∧
          (compile_letexps_alt_pre cfg v_2 →
              from_list
                  (from_pair from_mlstring_mlstring_mlstring
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
                  (compile_letexps_alt cfg v_2) =
                cv_compile_letexps_alt (from_flat_pattern_flat_pattern_config cfg)
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                    v_2)) ∧
            (compile_match_alt_pre cfg v_3 →
              from_pair cv.Num
                  (from_pair b2c (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)))
                  (compile_match_alt cfg v_3) =
                cv_compile_match_alt (from_flat_pattern_flat_pattern_config cfg)
                  (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v_3)) := by replayed

/- HOL4: (compile_dec_alt_pre t0 n next env envs v ⇒
   from_pair cv$Num
     (from_pair from_source_to_flat_source_to_flat_next_indices
        (from_pair from_source_to_flat_source_to_flat_environment
           (from_pair from_source_to_flat_source_to_flat_environment_generation_store
              (from_list from_flatLang_flatLang_exp)))) (compile_dec_alt t0 n next env envs v) =
   cv_compile_dec_alt (from_list from_mlstring_mlstring_mlstring t0) (cv$Num n)
     (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
     (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_ast_ast_dec v)) ∧
  (compile_decs_alt_pre t n next env envs v ⇒
   from_pair cv$Num
     (from_pair from_source_to_flat_source_to_flat_next_indices
        (from_pair from_source_to_flat_source_to_flat_environment
           (from_pair from_source_to_flat_source_to_flat_environment_generation_store
              (from_list from_flatLang_flatLang_exp)))) (compile_decs_alt t n next env envs v) =
   cv_compile_decs_alt (from_list from_mlstring_mlstring_mlstring t) (cv$Num n)
     (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
     (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_list from_ast_ast_dec v)) -/
theorem cv_compile_dec_alt_thm (t0 : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store) (v : dec) (t : List mlstring) :
    ∀ (v_1 : List dec),
      (compile_dec_alt_pre t0 n next env envs v →
          from_pair cv.Num
              (from_pair from_source_to_flat_source_to_flat_next_indices
                (from_pair from_source_to_flat_source_to_flat_environment
                  (from_pair from_source_to_flat_source_to_flat_environment_generation_store
                    (from_list from_flatLang_flatLang_exp))))
              (compile_dec_alt t0 n next env envs v) =
            cv_compile_dec_alt (from_list from_mlstring_mlstring_mlstring t0) (cv.Num n)
              (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
              (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_ast_ast_dec v)) ∧
        (compile_decs_alt_pre t n next env envs v_1 →
          from_pair cv.Num
              (from_pair from_source_to_flat_source_to_flat_next_indices
                (from_pair from_source_to_flat_source_to_flat_environment
                  (from_pair from_source_to_flat_source_to_flat_environment_generation_store
                    (from_list from_flatLang_flatLang_exp))))
              (compile_decs_alt t n next env envs v_1) =
            cv_compile_decs_alt (from_list from_mlstring_mlstring_mlstring t) (cv.Num n)
              (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
              (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_list from_ast_ast_dec v_1)) := by replayed

/- HOL4: cv$Num closure_tag = cv$Num 30 -/
theorem cv_closure_tag_thm : cv.Num closure_tag = cv.Num 30 := by replayed

/- HOL4: b2c (pure v) = cv_closLang_pure (from_closLang_closLang_exp v) -/
theorem cv_closLang_pure_thm (v : closLang.exp) :
    b2c (closLang.pure v) = cv_closLang_pure (from_closLang_closLang_exp v) := by replayed

/- HOL4: b2c (pure_op op) = cv_closLang_pure_op (from_closLang_closLang_op op) -/
theorem cv_closLang_pure_op_thm (op : closLang.op) :
    b2c (closLang.pure_op op) = cv_closLang_pure_op (from_closLang_closLang_op op) := by replayed

/- HOL4: (closLang_has_install_pre v ⇒ b2c (has_install v) = cv_closLang_has_install (from_closLang_closLang_exp v)) ∧
  (closLang_has_install_list_pre v ⇒
   b2c (has_install_list v) = cv_closLang_has_install_list (from_list from_closLang_closLang_exp v)) -/
theorem cv_closLang_has_install_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp),
      (closLang_has_install_pre v → b2c (has_install v) = cv_closLang_has_install (from_closLang_closLang_exp v)) ∧
        (closLang_has_install_list_pre v_1 →
          b2c (has_install_list v_1) = cv_closLang_has_install_list (from_list from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: cv$Num v.start = cv_clos_to_bvl_recordtype.config.seldef.start (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_start_thm (v : clos_to_bvl.config) :
    cv.Num (clos_to_bvl.config.start v) =
      cv_clos_to_bvl_recordtype.config.seldef.start (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: cv$Num v.next_loc = cv_clos_to_bvl_recordtype.config.seldef.next_loc (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_next_loc_thm (v : clos_to_bvl.config) :
    cv.Num (clos_to_bvl.config.next_loc v) =
      cv_clos_to_bvl_recordtype.config.seldef.next_loc (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: cv$Num v.max_app = cv_clos_to_bvl_recordtype.config.seldef.max_app (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_max_app_thm (v : clos_to_bvl.config) :
    cv.Num (clos_to_bvl.config.max_app v) =
      cv_clos_to_bvl_recordtype.config.seldef.max_app (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: from_option from_clos_known_clos_known_config v.known_conf =
  cv_clos_to_bvl_recordtype.config.seldef.known_conf (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_known_conf_thm (v : clos_to_bvl.config) :
    from_option from_clos_known_clos_known_config (clos_to_bvl.config.known_conf v) =
      cv_clos_to_bvl_recordtype.config.seldef.known_conf (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: b2c v.do_mti = cv_clos_to_bvl_recordtype.config.seldef.do_mti (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_do_mti_thm (v : clos_to_bvl.config) :
    b2c (clos_to_bvl.config.do_mti v) =
      cv_clos_to_bvl_recordtype.config.seldef.do_mti (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: b2c v.do_call = cv_clos_to_bvl_recordtype.config.seldef.do_call (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_do_call_thm (v : clos_to_bvl.config) :
    b2c (clos_to_bvl.config.do_call v) =
      cv_clos_to_bvl_recordtype.config.seldef.do_call (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: clos_to_bvl_recc_Lets_pre n nargs k rest ⇒
  from_bvl_bvl_exp (recc_Lets n nargs k rest) =
  cv_clos_to_bvl_recc_Lets (cv$Num n) (from_list cv$Num nargs) (cv$Num k) (from_bvl_bvl_exp rest) -/
theorem cv_clos_to_bvl_recc_Lets_thm (n : Nat) (nargs : List Nat) (k : Nat) (rest : bvl.exp) :
    clos_to_bvl_recc_Lets_pre n nargs k rest →
      from_bvl_bvl_exp (recc_Lets n nargs k rest) =
        cv_clos_to_bvl_recc_Lets (cv.Num n) (from_list cv.Num nargs) (cv.Num k) (from_bvl_bvl_exp rest) := by replayed

/- HOL4: from_bvl_bvl_exp (recc_Let n num_args i) = cv_clos_to_bvl_recc_Let (cv$Num n) (cv$Num num_args) (cv$Num i) -/
theorem cv_clos_to_bvl_recc_Let_thm (n : Nat) (num_args : Nat) (i : Nat) :
    from_bvl_bvl_exp (recc_Let n num_args i) = cv_clos_to_bvl_recc_Let (cv.Num n) (cv.Num num_args) (cv.Num i) := by replayed

/- HOL4: from_bvl_bvl_exp (recc_Let0 n num_args i) = cv_clos_to_bvl_recc_Let0 (cv$Num n) (cv$Num num_args) (cv$Num i) -/
theorem cv_clos_to_bvl_recc_Let0_thm (n : Nat) (num_args : Nat) (i : Nat) :
    from_bvl_bvl_exp (recc_Let0 n num_args i) = cv_clos_to_bvl_recc_Let0 (cv.Num n) (cv.Num num_args) (cv.Num i) := by replayed

/- HOL4: cv$Num (partial_app_fn_location max_app tot prev) =
  cv_clos_to_bvl_partial_app_fn_location (cv$Num max_app) (cv$Num tot) (cv$Num prev) -/
theorem cv_clos_to_bvl_partial_app_fn_location_thm (max_app : Nat) (tot : Nat) (prev : Nat) :
    cv.Num (partial_app_fn_location max_app tot prev) =
      cv_clos_to_bvl_partial_app_fn_location (cv.Num max_app) (cv.Num tot) (cv.Num prev) := by replayed

/- HOL4: from_bvl_bvl_exp (partial_app_fn_location_code max_app tot_exp prev_exp) =
  cv_clos_to_bvl_partial_app_fn_location_code (f_a max_app) (from_bvl_bvl_exp tot_exp) (from_bvl_bvl_exp prev_exp) -/
theorem cv_clos_to_bvl_partial_app_fn_location_code_thm {α : Type} [Nonempty α] (max_app : α) (tot_exp : bvl.exp) (prev_exp : bvl.exp) (f_a : α → cv) :
    from_bvl_bvl_exp (partial_app_fn_location_code max_app tot_exp prev_exp) =
      cv_clos_to_bvl_partial_app_fn_location_code (f_a max_app) (from_bvl_bvl_exp tot_exp) (from_bvl_bvl_exp prev_exp) := by replayed

/- HOL4: cv$Num (part_hash v) = cv_clos_to_bvl_part_hash (from_closLang_closLang_const_part v) -/
theorem cv_clos_to_bvl_part_hash_thm (v : const_part) :
    cv.Num (part_hash v) = cv_clos_to_bvl_part_hash (from_closLang_closLang_const_part v) := by replayed

/- HOL4: cv$Num (num_stubs max_app) = cv_clos_to_bvl_num_stubs (cv$Num max_app) -/
theorem cv_clos_to_bvl_num_stubs_thm (max_app : Nat) :
    cv.Num (num_stubs max_app) = cv_clos_to_bvl_num_stubs (cv.Num max_app) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_label n) = cv_clos_to_bvl_mk_label (cv$Num n) -/
theorem cv_clos_to_bvl_mk_label_thm (n : Nat) :
    from_bvl_bvl_exp (mk_label n) = cv_clos_to_bvl_mk_label (cv.Num n) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_el b i) = cv_clos_to_bvl_mk_el (from_bvl_bvl_exp b) (from_bvl_bvl_exp i) -/
theorem cv_clos_to_bvl_mk_el_thm (b : bvl.exp) (i : bvl.exp) :
    from_bvl_bvl_exp (mk_el b i) = cv_clos_to_bvl_mk_el (from_bvl_bvl_exp b) (from_bvl_bvl_exp i) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_const n) = cv_clos_to_bvl_mk_const (cv$Num n) -/
theorem cv_clos_to_bvl_mk_const_thm (n : Nat) :
    from_bvl_bvl_exp (mk_const n) = cv_clos_to_bvl_mk_const (cv.Num n) := by replayed

/- HOL4: from_bvl_bvl_exp (mk_cl_call cl args) =
  cv_clos_to_bvl_mk_cl_call (from_bvl_bvl_exp cl) (from_list from_bvl_bvl_exp args) -/
theorem cv_clos_to_bvl_mk_cl_call_thm (cl : bvl.exp) (args : List bvl.exp) :
    from_bvl_bvl_exp (mk_cl_call cl args) =
      cv_clos_to_bvl_mk_cl_call (from_bvl_bvl_exp cl) (from_list from_bvl_bvl_exp args) := by replayed

/- HOL4: from_bvl_bvl_exp (init_globals max_app start_loc) = cv_clos_to_bvl_init_globals (cv$Num max_app) (cv$Num start_loc) -/
theorem cv_clos_to_bvl_init_globals_thm (max_app : Nat) (start_loc : Nat) :
    from_bvl_bvl_exp (init_globals max_app start_loc) = cv_clos_to_bvl_init_globals (cv.Num max_app) (cv.Num start_loc) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) (init_code max_app) =
  cv_clos_to_bvl_init_code (cv$Num max_app) -/
theorem cv_clos_to_bvl_init_code_thm (max_app : Nat) :
    from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) (init_code max_app) =
      cv_clos_to_bvl_init_code (cv.Num max_app) := by replayed

/- HOL4: from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names es l) =
  cv_clos_to_bvl_get_src_names (from_list from_closLang_closLang_exp es)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l) -/
theorem cv_clos_to_bvl_get_src_names_thm (es : List closLang.exp) (l : spt mlstring) :
    from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names es l) =
      cv_clos_to_bvl_get_src_names (from_list from_closLang_closLang_exp es)
        (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l) := by replayed

/- HOL4: (clos_to_bvl_get_src_names_sing_pre v l ⇒
   from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names_sing v l) =
   cv_clos_to_bvl_get_src_names_sing (from_closLang_closLang_exp v)
     (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l)) ∧
  (clos_to_bvl_get_src_names_list_pre v l ⇒
   from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names_list v l) =
   cv_clos_to_bvl_get_src_names_list (from_list from_closLang_closLang_exp v)
     (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l)) -/
theorem cv_clos_to_bvl_get_src_names_sing_thm (v : closLang.exp) (l : spt mlstring) :
    ∀ (v_1 : List closLang.exp),
      (clos_to_bvl_get_src_names_sing_pre v l →
          from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names_sing v l) =
            cv_clos_to_bvl_get_src_names_sing (from_closLang_closLang_exp v)
              (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l)) ∧
        (clos_to_bvl_get_src_names_list_pre v_1 l →
          from_sptree_sptree_spt from_mlstring_mlstring_mlstring (get_src_names_list v_1 l) =
            cv_clos_to_bvl_get_src_names_list (from_list from_closLang_closLang_exp v_1)
              (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l)) := by replayed

/- HOL4: f_a (generic_app_fn_location n) = cv_clos_to_bvl_generic_app_fn_location (f_a n) -/
theorem cv_clos_to_bvl_generic_app_fn_location_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : α) :
    f_a (generic_app_fn_location n) = cv_clos_to_bvl_generic_app_fn_location (f_a n) := by replayed

/- HOL4: from_bvl_bvl_exp (generate_partial_app_closure_fn total_args prev_args) =
  cv_clos_to_bvl_generate_partial_app_closure_fn (cv$Num total_args) (cv$Num prev_args) -/
theorem cv_clos_to_bvl_generate_partial_app_closure_fn_thm (total_args : Nat) (prev_args : Nat) :
    from_bvl_bvl_exp (generate_partial_app_closure_fn total_args prev_args) =
      cv_clos_to_bvl_generate_partial_app_closure_fn (cv.Num total_args) (cv.Num prev_args) := by replayed

/- HOL4: from_bvl_bvl_exp (generate_generic_app max_app n) = cv_clos_to_bvl_generate_generic_app (f_a max_app) (cv$Num n) -/
theorem cv_clos_to_bvl_generate_generic_app_thm {α : Type} [Nonempty α] (max_app : α) (n : Nat) (f_a : α → cv) :
    from_bvl_bvl_exp (generate_generic_app max_app n) = cv_clos_to_bvl_generate_generic_app (f_a max_app) (cv.Num n) := by replayed

/- HOL4: from_list from_bvl_bvl_exp (free_let cl n) = cv_clos_to_bvl_free_let (from_bvl_bvl_exp cl) (cv$Num n) -/
theorem cv_clos_to_bvl_free_let_thm (cl : bvl.exp) (n : Nat) :
    from_list from_bvl_bvl_exp (free_let cl n) = cv_clos_to_bvl_free_let (from_bvl_bvl_exp cl) (cv.Num n) := by replayed

/- HOL4: from_bvl_bvl_exp force_thunk_code = cv_clos_to_bvl_force_thunk_code (cv$Num 0) -/
theorem cv_clos_to_bvl_force_thunk_code_thm :
    from_bvl_bvl_exp force_thunk_code = cv_clos_to_bvl_force_thunk_code (cv.Num 0) := by replayed

/- HOL4: from_pair from_clos_to_bvl_clos_to_bvl_config
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata))))
    (compile c0 es) =
  cv_clos_to_bvl_compile (from_clos_to_bvl_clos_to_bvl_config c0) (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_to_bvl_compile_thm (c0 : clos_to_bvl.config) (es : List closLang.exp) :
    from_pair from_clos_to_bvl_clos_to_bvl_config
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata))))
        (clos_to_bvl.compile c0 es) =
      cv_clos_to_bvl_compile (from_clos_to_bvl_clos_to_bvl_config c0) (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (compile_prog max_app prog) =
  cv_clos_to_bvl_compile_prog (cv$Num max_app)
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))) prog) -/
theorem cv_clos_to_bvl_compile_prog_thm (max_app : Nat) (prog : List (Nat × Nat × closLang.exp × metadata)) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
        (clos_to_bvl.compile_prog max_app prog) =
      cv_clos_to_bvl_compile_prog (cv.Num max_app)
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
          prog) := by replayed

/- HOL4: from_closLang_closLang_op (compile_op v) = cv_clos_to_bvl_compile_op (from_closLang_closLang_op v) -/
theorem cv_clos_to_bvl_compile_op_thm (v : closLang.op) :
    from_closLang_closLang_op (clos_to_bvl.compile_op v) = cv_clos_to_bvl_compile_op (from_closLang_closLang_op v) := by replayed

/- HOL4: (clos_to_bvl_compile_exp_sing_pre max_app v aux ⇒
   from_pair from_bvl_bvl_exp (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)))
     (compile_exp_sing max_app v aux) =
   cv_clos_to_bvl_compile_exp_sing (cv$Num max_app) (from_closLang_closLang_exp v)
     (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) aux)) ∧
  (clos_to_bvl_compile_exp_list_pre max_app v aux ⇒
   from_pair (from_list from_bvl_bvl_exp) (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)))
     (compile_exp_list max_app v aux) =
   cv_clos_to_bvl_compile_exp_list (cv$Num max_app) (from_list from_closLang_closLang_exp v)
     (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) aux)) -/
theorem cv_clos_to_bvl_compile_exp_sing_thm (max_app : Nat) (v : closLang.exp) (aux : List (Nat × Nat × bvl.exp)) :
    ∀ (v_1 : List closLang.exp),
      (clos_to_bvl_compile_exp_sing_pre max_app v aux →
          from_pair from_bvl_bvl_exp (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)))
              (compile_exp_sing max_app v aux) =
            cv_clos_to_bvl_compile_exp_sing (cv.Num max_app) (from_closLang_closLang_exp v)
              (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) aux)) ∧
        (clos_to_bvl_compile_exp_list_pre max_app v_1 aux →
          from_pair (from_list from_bvl_bvl_exp) (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)))
              (compile_exp_list max_app v_1 aux) =
            cv_clos_to_bvl_compile_exp_list (cv.Num max_app) (from_list from_closLang_closLang_exp v_1)
              (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) aux)) := by replayed

/- HOL4: from_closLang_closLang_op (compile_const v) = cv_clos_to_bvl_compile_const (from_closLang_closLang_const v) -/
theorem cv_clos_to_bvl_compile_const_thm (v : const) :
    from_closLang_closLang_op (compile_const v) = cv_clos_to_bvl_compile_const (from_closLang_closLang_const v) := by replayed

/- HOL4: from_pair from_clos_to_bvl_clos_to_bvl_config
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))))
    (compile_common c es) =
  cv_clos_to_bvl_compile_common (from_clos_to_bvl_clos_to_bvl_config c) (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_to_bvl_compile_common_thm (c : clos_to_bvl.config) (es : List closLang.exp) :
    from_pair from_clos_to_bvl_clos_to_bvl_config
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))))
        (compile_common c es) =
      cv_clos_to_bvl_compile_common (from_clos_to_bvl_clos_to_bvl_config c) (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: from_pair (from_list f_a) (from_list f_a) (code_split v xs ys) =
  cv_clos_to_bvl_code_split (from_list f_a v) (from_list f_a xs) (from_list f_a ys) -/
theorem cv_clos_to_bvl_code_split_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List α) (xs : List α) (ys : List α) :
    from_pair (from_list f_a) (from_list f_a) (code_split v xs ys) =
      cv_clos_to_bvl_code_split (from_list f_a v) (from_list f_a xs) (from_list f_a ys) := by replayed

/- HOL4: clos_to_bvl_code_sort_pre v ⇒
  from_list (from_pair cv$Num f_a) (code_sort v) = cv_clos_to_bvl_code_sort (from_list (from_pair cv$Num f_a) v) -/
theorem cv_clos_to_bvl_code_sort_thm {α : Type} [Nonempty α] (v : List (Nat × α)) (f_a : α → cv) :
    clos_to_bvl_code_sort_pre v →
      from_list (from_pair cv.Num f_a) (code_sort v) = cv_clos_to_bvl_code_sort (from_list (from_pair cv.Num f_a) v) := by replayed

/- HOL4: from_list (from_pair cv$Num f_a) (code_merge xs ys) =
  cv_clos_to_bvl_code_merge (from_list (from_pair cv$Num f_a) xs) (from_list (from_pair cv$Num f_a) ys) -/
theorem cv_clos_to_bvl_code_merge_thm {α : Type} [Nonempty α] (f_a : α → cv) (xs : List (Nat × α)) (ys : List (Nat × α)) :
    from_list (from_pair cv.Num f_a) (code_merge xs ys) =
      cv_clos_to_bvl_code_merge (from_list (from_pair cv.Num f_a) xs) (from_list (from_pair cv.Num f_a) ys) := by replayed

/- HOL4: from_pair cv$Num from_bvl_bvl_exp (code_for_recc_case n num_args c) =
  cv_clos_to_bvl_code_for_recc_case (cv$Num n) (cv$Num num_args) (from_bvl_bvl_exp c) -/
theorem cv_clos_to_bvl_code_for_recc_case_thm (n : Nat) (num_args : Nat) (c : bvl.exp) :
    from_pair cv.Num from_bvl_bvl_exp (code_for_recc_case n num_args c) =
      cv_clos_to_bvl_code_for_recc_case (cv.Num n) (cv.Num num_args) (from_bvl_bvl_exp c) := by replayed

/- HOL4: from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
    (chain_exps i v) = cv_clos_to_bvl_chain_exps (cv$Num i) (from_list from_closLang_closLang_exp v) -/
theorem cv_clos_to_bvl_chain_exps_thm (i : Nat) (v : List closLang.exp) :
    from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
        (chain_exps i v) =
      cv_clos_to_bvl_chain_exps (cv.Num i) (from_list from_closLang_closLang_exp v) := by replayed

/- HOL4: clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3 ⇒
  from_bvl_bvl_exp (build_recc_lets nargs vs n1 fns_l c3) =
  cv_clos_to_bvl_build_recc_lets (from_list cv$Num nargs) (from_list cv$Num vs) (cv$Num n1) (cv$Num fns_l)
    (from_bvl_bvl_exp c3) -/
theorem cv_clos_to_bvl_build_recc_lets_thm (nargs : List Nat) (vs : List Nat) (n1 : Nat) (fns_l : Nat) (c3 : bvl.exp) :
    clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3 →
      from_bvl_bvl_exp (build_recc_lets nargs vs n1 fns_l c3) =
        cv_clos_to_bvl_build_recc_lets (from_list cv.Num nargs) (from_list cv.Num vs) (cv.Num n1) (cv.Num fns_l)
          (from_bvl_bvl_exp c3) := by replayed

/- HOL4: from_pair cv$Num (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp))) (build_aux i v aux) =
  cv_clos_to_bvl_build_aux (cv$Num i) (from_list (from_pair cv$Num from_bvl_bvl_exp) v)
    (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) aux) -/
theorem cv_clos_to_bvl_build_aux_thm (i : Nat) (v : List (Nat × bvl.exp)) (aux : List (Nat × Nat × bvl.exp)) :
    from_pair cv.Num (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp))) (build_aux i v aux) =
      cv_clos_to_bvl_build_aux (cv.Num i) (from_list (from_pair cv.Num from_bvl_bvl_exp) v)
        (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) aux) := by replayed

/- HOL4: from_sptree_sptree_spt from_mlstring_mlstring_mlstring (add_src_names n v l) =
  cv_clos_to_bvl_add_src_names (cv$Num n) (from_list from_mlstring_mlstring_mlstring v)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l) -/
theorem cv_clos_to_bvl_add_src_names_thm (n : Nat) (v : List mlstring) (l : spt mlstring) :
    from_sptree_sptree_spt from_mlstring_mlstring_mlstring (add_src_names n v l) =
      cv_clos_to_bvl_add_src_names (cv.Num n) (from_list from_mlstring_mlstring_mlstring v)
        (from_sptree_sptree_spt from_mlstring_mlstring_mlstring l) := by replayed

/- HOL4: (clos_to_bvl_add_parts_pre v n aux acc ⇒
   from_pair cv$Num
     (from_pair cv$Num
        (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)))
           (from_list from_closLang_closLang_const_part))) (add_parts v n aux acc) =
   cv_clos_to_bvl_add_parts (from_closLang_closLang_const v) (cv$Num n)
     (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)) aux)
     (from_list from_closLang_closLang_const_part acc)) ∧
  (clos_to_bvl_add_parts_list_pre v n aux acc ⇒
   from_pair cv$Num
     (from_pair (from_list cv$Num)
        (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)))
           (from_list from_closLang_closLang_const_part))) (add_parts_list v n aux acc) =
   cv_clos_to_bvl_add_parts_list (from_list from_closLang_closLang_const v) (cv$Num n)
     (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)) aux)
     (from_list from_closLang_closLang_const_part acc)) -/
theorem cv_clos_to_bvl_add_parts_thm (v : const) (n : Nat) (aux : spt (List (const_part × Nat))) (acc : List const_part) :
    ∀ (v_1 : List const),
      (clos_to_bvl_add_parts_pre v n aux acc →
          from_pair cv.Num
              (from_pair cv.Num
                (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)))
                  (from_list from_closLang_closLang_const_part)))
              (add_parts v n aux acc) =
            cv_clos_to_bvl_add_parts (from_closLang_closLang_const v) (cv.Num n)
              (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)) aux)
              (from_list from_closLang_closLang_const_part acc)) ∧
        (clos_to_bvl_add_parts_list_pre v_1 n aux acc →
          from_pair cv.Num
              (from_pair (from_list cv.Num)
                (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)))
                  (from_list from_closLang_closLang_const_part)))
              (add_parts_list v_1 n aux acc) =
            cv_clos_to_bvl_add_parts_list (from_list from_closLang_closLang_const v_1) (cv.Num n)
              (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)) aux)
              (from_list from_closLang_closLang_const_part acc)) := by replayed

/- HOL4: from_pair cv$Num
    (from_pair cv$Num
       (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)))
          (from_list from_closLang_closLang_const_part))) (add_part n p aux acc) =
  cv_clos_to_bvl_add_part (cv$Num n) (from_closLang_closLang_const_part p)
    (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv$Num)) aux)
    (from_list from_closLang_closLang_const_part acc) -/
theorem cv_clos_to_bvl_add_part_thm (n : Nat) (p : const_part) (aux : spt (List (const_part × Nat))) (acc : List const_part) :
    from_pair cv.Num
        (from_pair cv.Num
          (from_pair (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)))
            (from_list from_closLang_closLang_const_part)))
        (add_part n p aux acc) =
      cv_clos_to_bvl_add_part (cv.Num n) (from_closLang_closLang_const_part p)
        (from_sptree_sptree_spt (from_list (from_pair from_closLang_closLang_const_part cv.Num)) aux)
        (from_list from_closLang_closLang_const_part acc) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (remove_ticks es) =
  cv_clos_ticks_remove_ticks (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_ticks_remove_ticks_thm (es : List closLang.exp) :
    from_list from_closLang_closLang_exp (remove_ticks es) =
      cv_clos_ticks_remove_ticks (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: (clos_ticks_remove_ticks_sing_pre v ⇒
   from_closLang_closLang_exp (remove_ticks_sing v) = cv_clos_ticks_remove_ticks_sing (from_closLang_closLang_exp v)) ∧
  (clos_ticks_remove_ticks_list_pre v ⇒
   from_list from_closLang_closLang_exp (remove_ticks_list v) =
   cv_clos_ticks_remove_ticks_list (from_list from_closLang_closLang_exp v)) ∧
  (clos_ticks_remove_ticks_let_pre v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (remove_ticks_let v) =
   cv_clos_ticks_remove_ticks_let (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_clos_ticks_remove_ticks_sing_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (v_2 : List (Nat × closLang.exp)),
      (clos_ticks_remove_ticks_sing_pre v →
          from_closLang_closLang_exp (clos_ticks.remove_ticks_sing v) =
            cv_clos_ticks_remove_ticks_sing (from_closLang_closLang_exp v)) ∧
        (clos_ticks_remove_ticks_list_pre v_1 →
            from_list from_closLang_closLang_exp (clos_ticks.remove_ticks_list v_1) =
              cv_clos_ticks_remove_ticks_list (from_list from_closLang_closLang_exp v_1)) ∧
          (clos_ticks_remove_ticks_let_pre v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (remove_ticks_let v_2) =
              cv_clos_ticks_remove_ticks_let (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_closLang_closLang_exp (SmartOp tra op xs) =
  cv_clos_op_SmartOp (from_backend_common_backend_common_tra tra) (from_closLang_closLang_op op)
    (from_list from_closLang_closLang_exp xs) -/
theorem cv_clos_op_SmartOp_thm (tra : backend_common.tra) (op : closLang.op) (xs : List closLang.exp) :
    from_closLang_closLang_exp (clos_op.SmartOp tra op xs) =
      cv_clos_op_SmartOp (from_backend_common_backend_common_tra tra) (from_closLang_closLang_op op)
        (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (SmartOp' tra op xs) =
  cv_clos_op_SmartOp' (f_a tra) (from_closLang_closLang_op op) (from_list from_closLang_closLang_exp xs) -/
theorem cv_clos_op_SmartOp'_thm {α : Type} [Nonempty α] (tra : α) (op : closLang.op) (xs : List closLang.exp) (f_a : α → cv) :
    from_option from_closLang_closLang_exp (SmartOp' tra op xs) =
      cv_clos_op_SmartOp' (f_a tra) (from_closLang_closLang_op op) (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_closLang_closLang_exp (MakeInt i) = cv_clos_op_MakeInt (from_int i) -/
theorem cv_clos_op_MakeInt_thm (i : Int) :
    from_closLang_closLang_exp (MakeInt i) = cv_clos_op_MakeInt (from_int i) := by replayed

/- HOL4: from_closLang_closLang_exp (MakeBool b) = cv_clos_op_MakeBool (b2c b) -/
theorem cv_clos_op_MakeBool_thm (b : Prop) :
    from_closLang_closLang_exp (MakeBool b) = cv_clos_op_MakeBool (b2c b) := by replayed

/- HOL4: clos_op_lift_exps_pre v n binds ⇒
  from_pair (from_list from_closLang_closLang_exp) (from_pair cv$Num (from_list from_closLang_closLang_exp))
    (lift_exps v n binds) =
  cv_clos_op_lift_exps (from_list from_closLang_closLang_exp v) (cv$Num n) (from_list from_closLang_closLang_exp binds) -/
theorem cv_clos_op_lift_exps_thm (v : List closLang.exp) (n : Nat) (binds : List closLang.exp) :
    clos_op_lift_exps_pre v n binds →
      from_pair (from_list from_closLang_closLang_exp) (from_pair cv.Num (from_list from_closLang_closLang_exp))
          (lift_exps v n binds) =
        cv_clos_op_lift_exps (from_list from_closLang_closLang_exp v) (cv.Num n)
          (from_list from_closLang_closLang_exp binds) := by replayed

/- HOL4: b2c (is_Var v) = cv_clos_op_is_Var (from_closLang_closLang_exp v) -/
theorem cv_clos_op_is_Var_thm (v : closLang.exp) :
    b2c (is_Var v) = cv_clos_op_is_Var (from_closLang_closLang_exp v) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (int_op op i j) =
  cv_clos_op_int_op (from_closLang_closLang_op op) (from_int i) (from_int j) -/
theorem cv_clos_op_int_op_thm (op : closLang.op) (i : Int) (j : Int) :
    from_option from_closLang_closLang_exp (clos_op.int_op op i j) =
      cv_clos_op_int_op (from_closLang_closLang_op op) (from_int i) (from_int j) := by replayed

/- HOL4: from_closLang_closLang_exp (eq_pure x y) =
  cv_clos_op_eq_pure (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_pure_thm (x : closLang.exp) (y : closLang.exp) :
    from_closLang_closLang_exp (eq_pure x y) =
      cv_clos_op_eq_pure (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_misc_misc_app_list from_closLang_closLang_exp (eq_pure_list xs) =
  cv_clos_op_eq_pure_list (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) xs) -/
theorem cv_clos_op_eq_pure_list_thm (xs : List (closLang.exp × closLang.exp)) :
    from_misc_misc_app_list from_closLang_closLang_exp (eq_pure_list xs) =
      cv_clos_op_eq_pure_list (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) xs) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_op x y) =
  cv_clos_op_eq_op (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_op_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_op x y) =
      cv_clos_op_eq_op (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_direct x y) =
  cv_clos_op_eq_direct (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_direct_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_direct x y) =
      cv_clos_op_eq_direct (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_direct_nil x y) =
  cv_clos_op_eq_direct_nil (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_direct_nil_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_direct_nil x y) =
      cv_clos_op_eq_direct_nil (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_direct_constant x y) =
  cv_clos_op_eq_direct_constant (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_direct_constant_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_direct_constant x y) =
      cv_clos_op_eq_direct_constant (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_direct_const x y) =
  cv_clos_op_eq_direct_const (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_direct_const_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_direct_const x y) =
      cv_clos_op_eq_direct_const (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (eq_any x y) =
  cv_clos_op_eq_any (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_eq_any_thm (x : closLang.exp) (y : closLang.exp) :
    from_option from_closLang_closLang_exp (eq_any x y) =
      cv_clos_op_eq_any (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: b2c (dont_lift x) = cv_clos_op_dont_lift (from_closLang_closLang_exp x) -/
theorem cv_clos_op_dont_lift_thm (x : closLang.exp) :
    b2c (dont_lift x) = cv_clos_op_dont_lift (from_closLang_closLang_exp x) := by replayed

/- HOL4: from_option (from_pair cv$Num cv$Num) (dest_TagLenEq v) = cv_clos_op_dest_TagLenEq (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_TagLenEq_thm (v : closLang.op) :
    from_option (from_pair cv.Num cv.Num) (dest_TagLenEq v) = cv_clos_op_dest_TagLenEq (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option cv$Num (dest_TagEq v) = cv_clos_op_dest_TagEq (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_TagEq_thm (v : closLang.op) :
    from_option cv.Num (dest_TagEq v) = cv_clos_op_dest_TagEq (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option (from_pair from_int from_int) (dest_Op_Consts x y) =
  cv_clos_op_dest_Op_Consts (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) -/
theorem cv_clos_op_dest_Op_Consts_thm (x : closLang.exp) (y : closLang.exp) :
    from_option (from_pair from_int from_int) (dest_Op_Consts x y) =
      cv_clos_op_dest_Op_Consts (from_closLang_closLang_exp x) (from_closLang_closLang_exp y) := by replayed

/- HOL4: from_option cv$Num (dest_LenEq v) = cv_clos_op_dest_LenEq (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_LenEq_thm (v : closLang.op) :
    from_option cv.Num (dest_LenEq v) = cv_clos_op_dest_LenEq (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option cv$Num (dest_ElemAt v) = cv_clos_op_dest_ElemAt (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_ElemAt_thm (v : closLang.op) :
    from_option cv.Num (dest_ElemAt v) = cv_clos_op_dest_ElemAt (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option from_closLang_closLang_const_part (dest_Constant v) =
  cv_clos_op_dest_Constant (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_Constant_thm (v : closLang.op) :
    from_option from_closLang_closLang_const_part (clos_op.dest_Constant v) =
      cv_clos_op_dest_Constant (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option from_int (dest_Const v) = cv_clos_op_dest_Const (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_Const_thm (v : closLang.op) :
    from_option from_int (dest_Const v) = cv_clos_op_dest_Const (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option cv$Num (dest_Cons v) = cv_clos_op_dest_Cons (from_closLang_closLang_op v) -/
theorem cv_clos_op_dest_Cons_thm (v : closLang.op) :
    from_option cv.Num (clos_op.dest_Cons v) = cv_clos_op_dest_Cons (from_closLang_closLang_op v) := by replayed

/- HOL4: from_option from_closLang_closLang_exp (cons_op op t xs) =
  cv_clos_op_cons_op (from_closLang_closLang_op op) (cv$Num t) (from_list from_closLang_closLang_exp xs) -/
theorem cv_clos_op_cons_op_thm (op : closLang.op) (t : Nat) (xs : List closLang.exp) :
    from_option from_closLang_closLang_exp (cons_op op t xs) =
      cv_clos_op_cons_op (from_closLang_closLang_op op) (cv.Num t) (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: cv$Num (cons_measure x) = cv_clos_op_cons_measure (from_closLang_closLang_exp x) -/
theorem cv_clos_op_cons_measure_thm (x : closLang.exp) :
    cv.Num (cons_measure x) = cv_clos_op_cons_measure (from_closLang_closLang_exp x) := by replayed

/- HOL4: from_closLang_closLang_exp (ConjList v) = cv_clos_op_ConjList (from_list from_closLang_closLang_exp v) -/
theorem cv_clos_op_ConjList_thm (v : List closLang.exp) :
    from_closLang_closLang_exp (ConjList v) = cv_clos_op_ConjList (from_list from_closLang_closLang_exp v) := by replayed

/- HOL4: (clos_number_renumber_code_locs_list_pre n v ⇒
   from_pair cv$Num (from_list from_closLang_closLang_exp) (renumber_code_locs_list n v) =
   cv_clos_number_renumber_code_locs_list (cv$Num n) (from_list from_closLang_closLang_exp v)) ∧
  (clos_number_renumber_code_locs_pre n v ⇒
   from_pair cv$Num from_closLang_closLang_exp (renumber_code_locs n v) =
   cv_clos_number_renumber_code_locs (cv$Num n) (from_closLang_closLang_exp v)) -/
theorem cv_clos_number_renumber_code_locs_list_thm (n : Nat) (v : List closLang.exp) :
    ∀ (v_1 : closLang.exp),
      (clos_number_renumber_code_locs_list_pre n v →
          from_pair cv.Num (from_list from_closLang_closLang_exp) (renumber_code_locs_list n v) =
            cv_clos_number_renumber_code_locs_list (cv.Num n) (from_list from_closLang_closLang_exp v)) ∧
        (clos_number_renumber_code_locs_pre n v_1 →
          from_pair cv.Num from_closLang_closLang_exp (renumber_code_locs n v_1) =
            cv_clos_number_renumber_code_locs (cv.Num n) (from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (intro_multi max_app es) =
  cv_clos_mti_intro_multi (cv$Num max_app) (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_mti_intro_multi_thm (max_app : Nat) (es : List closLang.exp) :
    from_list from_closLang_closLang_exp (intro_multi max_app es) =
      cv_clos_mti_intro_multi (cv.Num max_app) (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (compile v max_app exps) =
  cv_clos_mti_compile (b2c v) (cv$Num max_app) (from_list from_closLang_closLang_exp exps) -/
theorem cv_clos_mti_compile_thm (v : Prop) (max_app : Nat) (exps : List closLang.exp) :
    from_list from_closLang_closLang_exp (clos_mti.compile v max_app exps) =
      cv_clos_mti_compile (b2c v) (cv.Num max_app) (from_list from_closLang_closLang_exp exps) := by replayed

/- HOL4: from_pair cv$Num from_closLang_closLang_exp (collect_args max_app num_args v) =
  cv_clos_mti_collect_args (cv$Num max_app) (cv$Num num_args) (from_closLang_closLang_exp v) -/
theorem cv_clos_mti_collect_args_thm (max_app : Nat) (num_args : Nat) (v : closLang.exp) :
    from_pair cv.Num from_closLang_closLang_exp (collect_args max_app num_args v) =
      cv_clos_mti_collect_args (cv.Num max_app) (cv.Num num_args) (from_closLang_closLang_exp v) := by replayed

/- HOL4: from_pair (from_list from_closLang_closLang_exp) from_closLang_closLang_exp (collect_apps max_app args v) =
  cv_clos_mti_collect_apps (cv$Num max_app) (from_list from_closLang_closLang_exp args) (from_closLang_closLang_exp v) -/
theorem cv_clos_mti_collect_apps_thm (max_app : Nat) (args : List closLang.exp) (v : closLang.exp) :
    from_pair (from_list from_closLang_closLang_exp) from_closLang_closLang_exp (collect_apps max_app args v) =
      cv_clos_mti_collect_apps (cv.Num max_app) (from_list from_closLang_closLang_exp args) (from_closLang_closLang_exp v) := by replayed

/- HOL4: b2c (var_list n v0 v) = cv_clos_letop_var_list (cv$Num n) (from_list from_closLang_closLang_exp v0) (from_list f_a v) -/
theorem cv_clos_letop_var_list_thm {α : Type} [Nonempty α] (n : Nat) (v0 : List closLang.exp) (v : List α) (f_a : α → cv) :
    b2c (clos_letop.var_list n v0 v) =
      cv_clos_letop_var_list (cv.Num n) (from_list from_closLang_closLang_exp v0) (from_list f_a v) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (let_op es) = cv_clos_letop_let_op (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_letop_let_op_thm (es : List closLang.exp) :
    from_list from_closLang_closLang_exp (let_op es) = cv_clos_letop_let_op (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: (clos_letop_let_op_sing_pre v ⇒
   from_closLang_closLang_exp (let_op_sing v) = cv_clos_letop_let_op_sing (from_closLang_closLang_exp v)) ∧
  (clos_letop_let_op_list_pre v ⇒
   from_list from_closLang_closLang_exp (let_op_list v) =
   cv_clos_letop_let_op_list (from_list from_closLang_closLang_exp v)) ∧
  (clos_letop_let_op_let_pre v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (let_op_let v) =
   cv_clos_letop_let_op_let (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_clos_letop_let_op_sing_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (v_2 : List (Nat × closLang.exp)),
      (clos_letop_let_op_sing_pre v →
          from_closLang_closLang_exp (clos_letop.let_op_sing v) =
            cv_clos_letop_let_op_sing (from_closLang_closLang_exp v)) ∧
        (clos_letop_let_op_list_pre v_1 →
            from_list from_closLang_closLang_exp (clos_letop.let_op_list v_1) =
              cv_clos_letop_let_op_list (from_list from_closLang_closLang_exp v_1)) ∧
          (clos_letop_let_op_let_pre v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (let_op_let v_2) =
              cv_clos_letop_let_op_let (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_option from_closLang_closLang_op (dest_op v args) =
  cv_clos_letop_dest_op (from_closLang_closLang_exp v) (from_list f_a args) -/
theorem cv_clos_letop_dest_op_thm {α : Type} [Nonempty α] (v : closLang.exp) (args : List α) (f_a : α → cv) :
    from_option from_closLang_closLang_op (clos_letop.dest_op v args) =
      cv_clos_letop_dest_op (from_closLang_closLang_exp v) (from_list f_a args) := by replayed

/- HOL4: cv$Num v.inline_max_body_size =
  cv_clos_known_recordtype.config.seldef.inline_max_body_size (from_clos_known_clos_known_config v) -/
theorem cv_clos_known_recordtype_config_seldef_inline_max_body_size_thm (v : clos_known.config) :
    cv.Num (clos_known.config.inline_max_body_size v) =
      cv_clos_known_recordtype.config.seldef.inline_max_body_size (from_clos_known_clos_known_config v) := by replayed

/- HOL4: cv$Num v.inline_factor = cv_clos_known_recordtype.config.seldef.inline_factor (from_clos_known_clos_known_config v) -/
theorem cv_clos_known_recordtype_config_seldef_inline_factor_thm (v : clos_known.config) :
    cv.Num (clos_known.config.inline_factor v) =
      cv_clos_known_recordtype.config.seldef.inline_factor (from_clos_known_clos_known_config v) := by replayed

/- HOL4: from_closLang_closLang_exp (mk_Ticks t tc n e) =
  cv_clos_known_mk_Ticks (from_backend_common_backend_common_tra t) (cv$Num tc) (cv$Num n)
    (from_closLang_closLang_exp e) -/
theorem cv_clos_known_mk_Ticks_thm (t : tra) (tc : Nat) (n : Nat) (e : closLang.exp) :
    from_closLang_closLang_exp (mk_Ticks t tc n e) =
      cv_clos_known_mk_Ticks (from_backend_common_backend_common_tra t) (cv.Num tc) (cv.Num n)
        (from_closLang_closLang_exp e) := by replayed

/- HOL4: from_clos_known_clos_known_val_approx (merge v0 v) =
  cv_clos_known_merge (from_clos_known_clos_known_val_approx v0) (from_clos_known_clos_known_val_approx v) -/
theorem cv_clos_known_merge_thm (v0 : val_approx) (v : val_approx) :
    from_clos_known_clos_known_val_approx (clos_known.merge v0 v) =
      cv_clos_known_merge (from_clos_known_clos_known_val_approx v0) (from_clos_known_clos_known_val_approx v) := by replayed

/- HOL4: from_pair (from_list (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx))
    (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known c v vs g) =
  cv_clos_known_known (from_clos_known_clos_known_config c) (from_list from_closLang_closLang_exp v)
    (from_list from_clos_known_clos_known_val_approx vs)
    (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g) -/
theorem cv_clos_known_known_thm (c : clos_known.config) (v : List closLang.exp) (vs : List val_approx) (g : spt val_approx) :
    from_pair (from_list (from_pair from_closLang_closLang_exp from_clos_known_clos_known_val_approx))
        (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) (known c v vs g) =
      cv_clos_known_known (from_clos_known_clos_known_config c) (from_list from_closLang_closLang_exp v)
        (from_list from_clos_known_clos_known_val_approx vs)
        (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g) := by replayed

/- HOL4: clos_known_known_op_pre v as g ⇒
  from_pair from_clos_known_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx)
    (known_op v as g) =
  cv_clos_known_known_op (from_closLang_closLang_op v) (from_list from_clos_known_clos_known_val_approx as)
    (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g) -/
theorem cv_clos_known_known_op_thm (v : closLang.op) (as : List val_approx) (g : spt val_approx) :
    clos_known_known_op_pre v as g →
      from_pair from_clos_known_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx)
          (known_op v as g) =
        cv_clos_known_known_op (from_closLang_closLang_op v) (from_list from_clos_known_clos_known_val_approx as)
          (from_sptree_sptree_spt from_clos_known_clos_known_val_approx g) := by replayed

/- HOL4: b2c (isGlobal v) = cv_clos_known_isGlobal (from_closLang_closLang_op v) -/
theorem cv_clos_known_isGlobal_thm (v : closLang.op) :
    b2c (isGlobal v) = cv_clos_known_isGlobal (from_closLang_closLang_op v) := by replayed

/- HOL4: from_clos_known_clos_known_globalOpt (gO_destApx v) =
  cv_clos_known_gO_destApx (from_clos_known_clos_known_val_approx v) -/
theorem cv_clos_known_gO_destApx_thm (v : val_approx) :
    from_clos_known_clos_known_globalOpt (gO_destApx v) =
      cv_clos_known_gO_destApx (from_clos_known_clos_known_val_approx v) := by replayed

/- HOL4: from_option cv$Num (get_size_sc limit e) = cv_clos_known_get_size_sc (cv$Num limit) (from_closLang_closLang_exp e) -/
theorem cv_clos_known_get_size_sc_thm (limit : Nat) (e : closLang.exp) :
    from_option cv.Num (get_size_sc limit e) = cv_clos_known_get_size_sc (cv.Num limit) (from_closLang_closLang_exp e) := by replayed

/- HOL4: cv$Num (get_size_sc_aux n vs) = cv_clos_known_get_size_sc_aux (cv$Num n) (from_list from_closLang_closLang_exp vs) -/
theorem cv_clos_known_get_size_sc_aux_thm (n : Nat) (vs : List closLang.exp) :
    cv.Num (get_size_sc_aux n vs) = cv_clos_known_get_size_sc_aux (cv.Num n) (from_list from_closLang_closLang_exp vs) := by replayed

/- HOL4: from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (free v) =
  cv_clos_known_free (from_list from_closLang_closLang_exp v) -/
theorem cv_clos_known_free_thm (v : List closLang.exp) :
    from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (clos_known.free v) =
      cv_clos_known_free (from_list from_closLang_closLang_exp v) := by replayed

/- HOL4: b2c (contains_closures v) = cv_clos_known_contains_closures (from_list from_closLang_closLang_exp v) -/
theorem cv_clos_known_contains_closures_thm (v : List closLang.exp) :
    b2c (contains_closures v) = cv_clos_known_contains_closures (from_list from_closLang_closLang_exp v) := by replayed

/- HOL4: from_pair (from_option from_clos_known_clos_known_config) (from_list from_closLang_closLang_exp) (compile v exps) =
  cv_clos_known_compile (from_option from_clos_known_clos_known_config v) (from_list from_closLang_closLang_exp exps) -/
theorem cv_clos_known_compile_thm (v : Option clos_known.config) (exps : List closLang.exp) :
    from_pair (from_option from_clos_known_clos_known_config) (from_list from_closLang_closLang_exp)
        (clos_known.compile v exps) =
      cv_clos_known_compile (from_option from_clos_known_clos_known_config v) (from_list from_closLang_closLang_exp exps) := by replayed

/- HOL4: b2c (closed x) = cv_clos_known_closed (from_closLang_closLang_exp x) -/
theorem cv_clos_known_closed_thm (x : closLang.exp) :
    b2c (clos_known.closed x) = cv_clos_known_closed (from_closLang_closLang_exp x) := by replayed

/- HOL4: from_list from_clos_known_clos_known_val_approx (clos_gen_noinline n i v) =
  cv_clos_known_clos_gen_noinline (cv$Num n) (cv$Num i) (from_list (from_pair cv$Num f_a) v) -/
theorem cv_clos_known_clos_gen_noinline_thm {α : Type} [Nonempty α] (n : Nat) (i : Nat) (v : List (Nat × α)) (f_a : α → cv) :
    from_list from_clos_known_clos_known_val_approx (clos_gen_noinline n i v) =
      cv_clos_known_clos_gen_noinline (cv.Num n) (cv.Num i) (from_list (from_pair cv.Num f_a) v) := by replayed

/- HOL4: from_clos_known_clos_known_val_approx (clos_approx max_size loc num_args body) =
  cv_clos_known_clos_approx (cv$Num max_size) (cv$Num loc) (cv$Num num_args) (from_closLang_closLang_exp body) -/
theorem cv_clos_known_clos_approx_thm (max_size : Nat) (loc : Nat) (num_args : Nat) (body : closLang.exp) :
    from_clos_known_clos_known_val_approx (clos_approx max_size loc num_args body) =
      cv_clos_known_clos_approx (cv.Num max_size) (cv.Num loc) (cv.Num num_args) (from_closLang_closLang_exp body) := by replayed

/- HOL4: from_closLang_closLang_exp (compile_init b) = cv_clos_interp_compile_init (b2c b) -/
theorem cv_clos_interp_compile_init_thm (b : Prop) :
    from_closLang_closLang_exp (compile_init b) = cv_clos_interp_compile_init (b2c b) := by replayed

/- HOL4: from_closLang_closLang_exp clos_interpreter = cv_clos_interp_clos_interpreter (cv$Num 0) -/
theorem cv_clos_interp_clos_interpreter_thm :
    from_closLang_closLang_exp clos_interpreter = cv_clos_interp_clos_interpreter (cv.Num 0) := by replayed

/- HOL4: from_closLang_closLang_exp clos_interpreter_body = cv_clos_interp_clos_interpreter_body (cv$Num 0) -/
theorem cv_clos_interp_clos_interpreter_body_thm :
    from_closLang_closLang_exp clos_interpreter_body = cv_clos_interp_clos_interpreter_body (cv.Num 0) := by replayed

/- HOL4: from_closLang_closLang_exp clos_interp_rev = cv_clos_interp_clos_interp_rev (cv$Num 0) -/
theorem cv_clos_interp_clos_interp_rev_thm :
    from_closLang_closLang_exp clos_interp_rev = cv_clos_interp_clos_interp_rev (cv.Num 0) := by replayed

/- HOL4: from_closLang_closLang_exp clos_interp_el = cv_clos_interp_clos_interp_el (cv$Num 0) -/
theorem cv_clos_interp_clos_interp_el_thm :
    from_closLang_closLang_exp clos_interp_el = cv_clos_interp_clos_interp_el (cv.Num 0) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (attach_interpreter xs) =
  cv_clos_interp_attach_interpreter (from_list from_closLang_closLang_exp xs) -/
theorem cv_clos_interp_attach_interpreter_thm (xs : List closLang.exp) :
    from_list from_closLang_closLang_exp (attach_interpreter xs) =
      cv_clos_interp_attach_interpreter (from_list from_closLang_closLang_exp xs) := by replayed

end to_data_cv
