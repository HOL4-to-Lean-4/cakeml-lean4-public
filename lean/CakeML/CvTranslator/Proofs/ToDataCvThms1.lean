import CakeML.Replay.ReplayedKernel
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

/- HOL4: T ⇒
  cv$Num (pair_size (λv1. v1) (option_size (pair_size (λv1. v1) (list_size (pair_size (λv1. v1) (λv1. v1))))) x_v) =
  cv_pair_size_lam_option_size_pair
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))) x_v) -/
theorem pair_size_lam_option_size_pair_ho (x_v : Nat × Option (Nat × List (Nat × Nat))) :
    True →
      cv.Num
          (pair_size (fun v1 => v1)
            (option_size (pair_size (fun v1 => v1) (list_size (pair_size (fun v1 => v1) fun v1 => v1)))) x_v) =
        cv_pair_size_lam_option_size_pair
          (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))) x_v) := by replayed

/- HOL4: T ⇒
  cv$Num (pair_size (λv1. v1) (list_size (pair_size (λv1. v1) (λv1. v1))) x_v) =
  cv_pair_size_lam_list_size_pair_s (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)) x_v) -/
theorem pair_size_lam_list_size_pair_s_ho (x_v : Nat × List (Nat × Nat)) :
    True →
      cv.Num (pair_size (fun v1 => v1) (list_size (pair_size (fun v1 => v1) fun v1 => v1)) x_v) =
        cv_pair_size_lam_list_size_pair_s (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: T ⇒ cv$Num (pair_size (λv2. v2) (λv2. v2) x_v) = cv_pair_size_lam_lam (from_pair cv$Num cv$Num x_v) -/
theorem pair_size_lam_lam_ho (x_v : Nat × Nat) :
    True → cv.Num (pair_size (fun v2 => v2) (fun v2 => v2) x_v) = cv_pair_size_lam_lam (from_pair cv.Num cv.Num x_v) := by replayed

/- HOL4: T ⇒
  cv$Num
    (option_size (pair_size (λv2. v2) (option_size (pair_size (λv2. v2) (list_size (pair_size (λv2. v2) (λv2. v2))))))
       x_v) =
  cv_option_size_pair_size_lam_opti
    (from_option (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_v) -/
theorem option_size_pair_size_lam_opti_ho (x_v : Option (Nat × Option (Nat × List (Nat × Nat)))) :
    True →
      cv.Num
          (option_size
            (pair_size (fun v2 => v2)
              (option_size (pair_size (fun v2 => v2) (list_size (pair_size (fun v2 => v2) fun v2 => v2)))))
            x_v) =
        cv_option_size_pair_size_lam_opti
          (from_option (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_v) := by replayed

/- HOL4: T ⇒
  cv$Num (option_size (pair_size (λv2. v2) (list_size (pair_size (λv2. v2) (λv2. v2)))) x_v) =
  cv_option_size_pair_size_lam_list (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem option_size_pair_size_lam_list_ho (x_v : Option (Nat × List (Nat × Nat))) :
    True →
      cv.Num (option_size (pair_size (fun v2 => v2) (list_size (pair_size (fun v2 => v2) fun v2 => v2))) x_v) =
        cv_option_size_pair_size_lam_list (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: T ⇒
  from_option from_bvi_bvi_exp (OPTION_MAP Tick x_v) =
  cv_OPTION_MAP_Tick_rewrite_wrappe (from_option from_bvi_bvi_exp x_v) -/
theorem OPTION_MAP_Tick_rewrite_wrappe_ho (x_v : Option bvi.exp) :
    True →
      from_option from_bvi_bvi_exp (OPTION_MAP bvi.Tick x_v) =
        cv_OPTION_MAP_Tick_rewrite_wrappe (from_option from_bvi_bvi_exp x_v) := by replayed

/- HOL4: T ⇒
  from_option cv$Num (OPTION_MAP FST x_v) =
  cv_OPTION_MAP_FST_SND (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem OPTION_MAP_FST_SND_ho (x_v : Option (Nat × List (Nat × Nat))) :
    True →
      from_option cv.Num (OPTION_MAP Prod.fst x_v) =
        cv_OPTION_MAP_FST_SND (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: T ⇒
  from_list from_flatLang_flatLang_exp (MAP (Var_local None) x_v) =
  cv_MAP_Var_local_None_CONS_implod (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem MAP_Var_local_None_CONS_implod_ho (x_v : List mlstring) :
    True →
      from_list from_flatLang_flatLang_exp (MAP (Var_local None) x_v) =
        cv_MAP_Var_local_None_CONS_implod (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: T ⇒ from_list from_bvl_bvl_exp (MAP Var x_v) = cv_MAP_Var (from_list cv$Num x_v) -/
theorem MAP_Var_ho (x_v : List Nat) :
    True → from_list from_bvl_bvl_exp (MAP bvl.Var x_v) = cv_MAP_Var (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
    (MAP (λ(v0,v1,v2). case v1 of (v3,v4) => (v0,v3,v4,Metadata v2 [Stub])) x_v) =
  cv_MAP_UNCURRY_lam_UNCURRY_lam_la
    (from_list (from_pair cv$Num (from_pair (from_pair cv$Num from_bvi_bvi_exp) from_mlstring_mlstring_mlstring)) x_v) -/
theorem MAP_UNCURRY_lam_UNCURRY_lam_la_ho (x_v : List (Nat × (Nat × bvi.exp) × mlstring)) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
          (MAP
            (fun (v0, (v1, v2)) =>
              match v1 with
              | (v3, v4) => (v0, v3, v4, Metadata v2 [Stub]))
            x_v) =
        cv_MAP_UNCURRY_lam_UNCURRY_lam_la
          (from_list (from_pair cv.Num (from_pair (from_pair cv.Num from_bvi_bvi_exp) from_mlstring_mlstring_mlstring))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (MAP string_imp x_v) =
  cv_MAP_string_imp_num_to_varn_lis (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem MAP_string_imp_num_to_varn_lis_ho (x_v : List mlstring) :
    True →
      from_list from_displayLang_displayLang_sExp (MAP string_imp x_v) =
        cv_MAP_string_imp_num_to_varn_lis (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (MAP String x_v) =
  cv_MAP_String (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem MAP_String_ho (x_v : List mlstring) :
    True →
      from_list from_displayLang_displayLang_sExp (MAP displayLang.String x_v) =
        cv_MAP_String (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP part_space_req x_v) = cv_MAP_part_space_req (from_list from_closLang_closLang_const_part x_v) -/
theorem MAP_part_space_req_ho (x_v : List const_part) :
    True →
      from_list cv.Num (MAP part_space_req x_v) = cv_MAP_part_space_req (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: T ⇒ from_list cv$Num (MAP ORD x_v) = cv_MAP_ORD_explode (from_list from_char x_v) -/
theorem MAP_ORD_explode_ho (x_v : List char) :
    True → from_list cv.Num (MAP ORD x_v) = cv_MAP_ORD_explode (from_list from_char x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a)))
    (MAP (optimise y_split_seq y_cut_size) x_v) =
  cv_MAP_optimise (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) x_v)
    (cv$Num y_cut_size) (b2c y_split_seq) -/
theorem MAP_optimise_ho {α : Type} [Nonempty α] (f_a : α → cv) (y_split_seq : Prop) (y_cut_size : Nat) (x_v : List (Nat × Nat × bvl.exp × α)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a)))
          (MAP (bvl_inline.optimise y_split_seq y_cut_size) x_v) =
        cv_MAP_optimise (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) x_v)
          (cv.Num y_cut_size) (b2c y_split_seq) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (pat_size ∘ FST) x_v) =
  cv_MAP_o_pat_size_FST
    (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)) x_v) -/
theorem MAP_o_pat_size_FST_ho (x_v : List (flatLang.pat × Nat × flatLang.exp)) :
    True →
      from_list cv.Num (MAP (pat_size ∘ Prod.fst) x_v) =
        cv_MAP_o_pat_size_FST
          (from_list (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (pat_size ∘ FST) x_v) =
  cv_MAP_o_pat_size_FST_1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) -/
theorem MAP_o_pat_size_FST_1_ho (x_v : List (flatLang.pat × flatLang.exp)) :
    True →
      from_list cv.Num (MAP (pat_size ∘ Prod.fst) x_v) =
        cv_MAP_o_pat_size_FST_1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP (FST ∘ SND) x_v) =
  cv_MAP_o_FST_SND
    (from_list
       (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
          (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
             (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op)))) x_v) -/
theorem MAP_o_FST_SND_ho (x_v : List (List v_ty × v_ty × Prop × Option assoc_op)) :
    True →
      from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP (Prod.fst ∘ Prod.snd) x_v) =
        cv_MAP_o_FST_SND
          (from_list
            (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
              (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
                (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op))))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_closLang_closLang_exp (MAP (FST ∘ SND ∘ SND) x_v) =
  cv_MAP_o_FST_o_SND_SND
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))) x_v) -/
theorem MAP_o_FST_o_SND_SND_ho (x_v : List (Nat × Nat × closLang.exp × metadata)) :
    True →
      from_list from_closLang_closLang_exp (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) x_v) =
        cv_MAP_o_FST_o_SND_SND
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_mlstring_mlstring_mlstring (MAP toString x_v) =
  cv_MAP_num_to_str_MAP_FST_toSorte (from_list cv$Num x_v) -/
theorem MAP_num_to_str_MAP_FST_toSorte_ho (x_v : List Nat) :
    True →
      from_list from_mlstring_mlstring_mlstring (MAP num_to_str x_v) =
        cv_MAP_num_to_str_MAP_FST_toSorte (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (MAP num_to_display x_v) = cv_MAP_num_to_display (from_list cv$Num x_v) -/
theorem MAP_num_to_display_ho (x_v : List Nat) :
    True →
      from_list from_displayLang_displayLang_sExp (MAP num_to_display x_v) = cv_MAP_num_to_display (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒ from_list from_bvi_bvi_exp (MAP (λv0. Var v0) x_v) = cv_MAP_lam_Var (from_list cv$Num x_v) -/
theorem MAP_lam_Var_ho (x_v : List Nat) :
    True → from_list from_bvi_bvi_exp (MAP (fun v0 => bvi.Var v0) x_v) = cv_MAP_lam_Var (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_option from_mlstring_mlstring_mlstring) (MAP (λv3. SOME (FST v3)) x_v) =
  cv_MAP_lam_SOME_FST
    (from_list
       (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
       x_v) -/
theorem MAP_lam_SOME_FST_ho (x_v : List (mlstring × mlstring × flatLang.exp)) :
    True →
      from_list (from_option from_mlstring_mlstring_mlstring) (MAP (fun v3 => some (Prod.fst v3)) x_v) =
        cv_MAP_lam_SOME_FST
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp
    (MAP (λv6. case v6 of (v7,v8) => Tuple [String v7; list_to_display ast_t_to_display v8]) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_Tupl
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_Tupl_ho (x_v : List (mlstring × List ast_t)) :
    True →
      from_list from_displayLang_displayLang_sExp
          (MAP
            (fun v6 =>
              match v6 with
              | (v7, v8) => Tuple [displayLang.String v7, Tuple (MAP ast_t_to_display v8)])
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_Tupl
          (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)) x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp
    (MAP (λv6. case v6 of (v7,v8) => Tuple [num_to_display v7; String «:=»; num_to_display v8]) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_Tupl_1_ho (x_v : List (Nat × Nat)) :
    True →
      from_list from_displayLang_displayLang_sExp
          (MAP
            (fun v6 =>
              match v6 with
              | (v7, v8) => Tuple [num_to_display v7, displayLang.String (implode (lit ":=")), num_to_display v8])
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (λv9. case v9 of (v10,v12,v14,v16,v17) => v14) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_ho (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    True →
      from_list cv.Num
          (MAP
            (fun v9 =>
              match v9 with
              | (_, v11) =>
                match v11 with
                | (_, v13) =>
                  match v13 with
                  | (v14, v15) =>
                    match v15 with
                    | (_, _) => v14)
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP (λv17. case v17 of (v18,v20,v22,v23) => (v18,v20,compile_any y_v'³' y_v'⁴' v20 v22,v23)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_9
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) (cv$Num y_v'⁴') (b2c y_v'³') -/
theorem MAP_lam_pair_CASE_lam_lam_pair_9_ho (y_v''' : Prop) (y_v'''' : Nat) (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          (MAP
            (fun v17 =>
              match v17 with
              | (v18, v19) =>
                match v19 with
                | (v20, v21) =>
                  match v21 with
                  | (v22, v23) => (v18, v20, compile_any y_v''' y_v'''' v20 v22, v23))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_9
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
            x_v)
          (cv.Num y_v'''') (b2c y_v''') := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP (λv15. case v15 of (v16,v18,v20,v21) => (v16,v18,let_op_sing v20,v21)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_8
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_8_ho (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          (MAP
            (fun v15 =>
              match v15 with
              | (v16, v17) =>
                match v17 with
                | (v18, v19) =>
                  match v19 with
                  | (v20, v21) => (v16, v18, bvl_inline.let_op_sing v20, v21))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_8
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP (λv13. case v13 of (v14,v16,v18,v19) => (v14,v16,remove_ticks_sing v18,v19)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_7
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_7_ho (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          (MAP
            (fun v13 =>
              match v13 with
              | (v14, v15) =>
                match v15 with
                | (v16, v17) =>
                  match v17 with
                  | (v18, v19) => (v14, v16, bvl_inline.remove_ticks_sing v18, v19))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_7
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (MAP (λv0. case v0 of (v1,v3,v5,v6) => v5) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_6
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_6_ho (x_v : List (Nat × Nat × bvl.exp × metadata)) :
    True →
      from_list from_bvl_bvl_exp
          (MAP
            (fun v0 =>
              match v0 with
              | (_, v2) =>
                match v2 with
                | (_, v4) =>
                  match v4 with
                  | (v5, _) => v5)
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_6
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))
    (MAP (λv3. case v3 of (v4,v6,v8,v9) => (v4,v6,remove_ticks_exp v8,v9)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_5
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_5_ho {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × Nat × bvi.exp × α)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)))
          (MAP
            (fun v3 =>
              match v3 with
              | (v4, v5) =>
                match v5 with
                | (v6, v7) =>
                  match v7 with
                  | (v8, v9) => (v4, v6, bvi_inline.remove_ticks_exp v8, v9))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_5
          (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP
       (λv4.
          case v4 of (v5,v7,v8) => (v5,v7,v8,Metadata (lookup_any (v5 − num_stubs y_max_app) y_v «unknown_clos_fun») []))
       x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_4 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_v)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv$Num y_max_app) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_4_ho (y_max_app : Nat) (y_v : spt mlstring) (x_v : List (Nat × Nat × bvl.exp)) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          (MAP
            (fun v4 =>
              match v4 with
              | (v5, v6) =>
                match v6 with
                | (v7, v8) =>
                  (v5, v7, v8,
                    Metadata (lookup_any (v5 - num_stubs y_max_app) y_v (implode (lit "unknown_clos_fun"))) []))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_4 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_v)
          (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv.Num y_max_app) := by replayed

/- HOL4: T ⇒
  from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d)))
    (MAP (λv0. case v0 of (v1,v3,v4) => (v1,v3,v4,y_md)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_3 (from_list (from_pair f_a (from_pair f_b f_c)) x_v) (f_d y_md) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_3_ho {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (y_md : δ) (x_v : List (α × β × γ)) :
    True →
      from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d)))
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                match v2 with
                | (v3, v4) => (v1, v3, v4, y_md))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_3 (from_list (from_pair f_a (from_pair f_b f_c)) x_v) (f_d y_md) := by replayed

/- HOL4: T ⇒
  from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b)))
    (MAP (λv0. case v0 of (v1,v3,v5,v6) => (v1,v3,annotate_sing v3 v5,v6)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_2
    (from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_2_ho {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (x_v : List (α × Nat × closLang.exp × β)) :
    True →
      from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b)))
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                match v2 with
                | (v3, v4) =>
                  match v4 with
                  | (v5, v6) => (v1, v3, annotate_sing v3 v5, v6))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_2
          (from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b))) x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
    (MAP (λv11. case v11 of (v12,v14,v16,v18,v19) => (v12,v14,v19)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_1
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_1_ho (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    True →
      from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
          (MAP
            (fun v11 =>
              match v11 with
              | (v12, v13) =>
                match v13 with
                | (v14, v15) =>
                  match v15 with
                  | (_, v17) =>
                    match v17 with
                    | (_, v19) => (v12, v14, v19))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_1
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp
    (MAP
       (λv2.
          case v2 of
            (v3,v5,v6) =>
              Tuple
                [list_to_display String v3; String v5;
                 list_to_display (λv7. case v7 of (v8,v9) => Tuple [String v8; list_to_display ast_t_to_display v9]) v6])
       x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_15
    (from_list
       (from_pair (from_list from_mlstring_mlstring_mlstring)
          (from_pair from_mlstring_mlstring_mlstring
             (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_15_ho (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) :
    True →
      from_list from_displayLang_displayLang_sExp
          (MAP
            (fun v2 =>
              match v2 with
              | (v3, v4) =>
                match v4 with
                | (v5, v6) =>
                  Tuple
                    [Tuple (MAP displayLang.String v3), displayLang.String v5,
                      Tuple
                        (MAP
                          (fun v7 =>
                            match v7 with
                            | (v8, v9) => Tuple [displayLang.String v8, Tuple (MAP ast_t_to_display v9)])
                          v6)])
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_15
          (from_list
            (from_pair (from_list from_mlstring_mlstring_mlstring)
              (from_pair from_mlstring_mlstring_mlstring
                (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)))))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp
    (MAP (λv2. case v2 of (v3,v5,v6) => Tuple [String v3; String v5; exp_to_display v6]) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_14
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_14_ho (x_v : List (mlstring × mlstring × ast.exp)) :
    True →
      from_list from_displayLang_displayLang_sExp
          (MAP
            (fun v2 =>
              match v2 with
              | (v3, v4) =>
                match v4 with
                | (v5, v6) => Tuple [displayLang.String v3, displayLang.String v5, exp_to_display v6])
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_14
          (from_list
            (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP (λv11. case v11 of (v12,v14,v16,v17) => (v12,v14,compile v16,v17)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_13
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_13_ho (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    True →
      from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          (MAP
            (fun v11 =>
              match v11 with
              | (v12, v13) =>
                match v13 with
                | (v14, v15) =>
                  match v15 with
                  | (v16, v17) => (v12, v14, data_space.compile v16, v17))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_13
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP (λv9. case v9 of (v10,v12,v14,v15) => (v10,v12,simp v14 Skip,v15)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_12
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_12_ho (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    True →
      from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          (MAP
            (fun v9 =>
              match v9 with
              | (v10, v11) =>
                match v11 with
                | (v12, v13) =>
                  match v13 with
                  | (v14, v15) => (v10, v12, simp v14 Skip, v15))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_12
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP (λv7. case v7 of (v8,v10,v12,v13) => (v8,v10,FST (compile v12 LN),v13)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_11
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_11_ho (x_v : List (Nat × Nat × dataLang.prog × metadata)) :
    True →
      from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          (MAP
            (fun v7 =>
              match v7 with
              | (v8, v9) =>
                match v9 with
                | (v10, v11) =>
                  match v11 with
                  | (v12, v13) => (v8, v10, Prod.fst (data_live.compile v12 LN), v13))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_11
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num
       (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
    (MAP (λv5. case v5 of (v6,v8,v10,v11) => (v6,v8,FST (compile_sing v8 (count_loop v8 0) T [] v10),v11)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair_10
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
       x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_10_ho (x_v : List (Nat × Nat × bvi.exp × metadata)) :
    True →
      from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
          (MAP
            (fun v5 =>
              match v5 with
              | (v6, v7) =>
                match v7 with
                | (v8, v9) =>
                  match v9 with
                  | (v10, v11) => (v6, v8, Prod.fst (bvi_to_data.compile_sing v8 (count_loop v8 0) True [] v10), v11))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair_10
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
            x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (MAP (λv8. case v8 of (v9,v10) => (encode_ctor_tag v9 (SOME y_v0'),v10)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___en (from_list (from_pair cv$Num cv$Num) x_v) (cv$Num y_v0') -/
theorem MAP_lam_pair_CASE_lam_lam___en_ho (y_v0' : Nat) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (MAP
            (fun v8 =>
              match v8 with
              | (v9, v10) => (encode_ctor_tag v9 (some y_v0'), v10))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___en (from_list (from_pair cv.Num cv.Num) x_v) (cv.Num y_v0') := by replayed

/- HOL4: T ⇒
  from_list (from_pair f_b (from_pair f_c f_d)) (MAP (λv2. case v2 of (v3,v4) => (v3,v4,y_data)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam____ (from_list (from_pair f_b f_c) x_v) (f_d y_data) -/
theorem MAP_lam_pair_CASE_lam_lam_____ho {β γ δ : Type} [Nonempty β] [Nonempty γ] [Nonempty δ] (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (y_data : δ) (x_v : List (β × γ)) :
    True →
      from_list (from_pair f_b (from_pair f_c f_d))
          (MAP
            (fun v2 =>
              match v2 with
              | (v3, v4) => (v3, v4, y_data))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam____ (from_list (from_pair f_b f_c) x_v) (f_d y_data) := by replayed

/- HOL4: T ⇒
  from_list cv$Num
    (MAP
       (λv0.
          case v0 of
            (v1,v2) =>
              1 + cons_measure_alt v1 + cons_measure_alt v2 + if cons_measure_alt v1 < cons_measure_alt v2 then 1 else 0)
       x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_____ (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam______ho (x_v : List (closLang.exp × closLang.exp)) :
    True →
      from_list cv.Num
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                1 + cons_measure_alt v1 + cons_measure_alt v2 +
                  if cons_measure_alt v1 < cons_measure_alt v2 then 1 else 0)
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_____
          (from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
       (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)))
    (MAP
       (λv12.
          (let v15 = y_v2 + 1 + FST v12; v16 = enc_num_to_name v15 in ((FST v12,v16),SND v12,v15,Var_local y_v1 v16)))
       x_v) =
  cv_MAP_lam_LET_lam_LET_lam_____FS (from_list (from_pair cv$Num from_flatLang_flatLang_pat) x_v) (cv$Num y_v2)
    (from_backend_common_backend_common_tra y_v1) -/
theorem MAP_lam_LET_lam_LET_lam_____FS_ho (y_v1 : tra) (y_v2 : Nat) (x_v : List (Nat × flatLang.pat)) :
    True →
      from_list
          (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
            (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
          (MAP
            (fun v12 =>
              let v15 := y_v2 + 1 + Prod.fst v12;
              let v16 := enc_num_to_name v15;
              ((Prod.fst v12, v16), Prod.snd v12, v15, Var_local y_v1 v16))
            x_v) =
        cv_MAP_lam_LET_lam_LET_lam_____FS (from_list (from_pair cv.Num from_flatLang_flatLang_pat) x_v) (cv.Num y_v2)
          (from_backend_common_backend_common_tra y_v1) := by replayed

/- HOL4: T ⇒
  from_list from_mlstring_mlstring_mlstring (MAP (λv4. join_strings y_v0 (FST v4)) x_v) =
  cv_MAP_lam_join_strings_FST
    (from_list
       (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
       x_v) (from_mlstring_mlstring_mlstring y_v0) -/
theorem MAP_lam_join_strings_FST_ho (y_v0 : mlstring) (x_v : List (mlstring × mlstring × flatLang.exp)) :
    True →
      from_list from_mlstring_mlstring_mlstring (MAP (fun v4 => join_strings y_v0 (Prod.fst v4)) x_v) =
        cv_MAP_lam_join_strings_FST
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
            x_v)
          (from_mlstring_mlstring_mlstring y_v0) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name)
    (MAP (λv3. (v3,Local None v3)) x_v) = cv_MAP_lam___Local_None (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem MAP_lam___Local_None_ho (x_v : List mlstring) :
    True →
      from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name)
          (MAP (fun v3 => (v3, Local None v3)) x_v) =
        cv_MAP_lam___Local_None (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: T ⇒ from_list from_bvl_bvl_exp (MAP (K (mk_const 0)) x_v) = cv_MAP_K_mk_const_0 (from_list cv$Num x_v) -/
theorem MAP_K_mk_const_0_ho (x_v : List Nat) :
    True → from_list from_bvl_bvl_exp (MAP (K (mk_const 0)) x_v) = cv_MAP_K_mk_const_0 (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list from_mlsexp_mlsexp_str_tree (MAP GrabLine x_v) =
  cv_MAP_GrabLine_display_to_str_tr (from_list from_mlsexp_mlsexp_str_tree x_v) -/
theorem MAP_GrabLine_display_to_str_tr_ho (x_v : List str_tree) :
    True →
      from_list from_mlsexp_mlsexp_str_tree (MAP GrabLine x_v) =
        cv_MAP_GrabLine_display_to_str_tr (from_list from_mlsexp_mlsexp_str_tree x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (get_var y_m y_l y_i) x_v) =
  cv_MAP_get_var (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_i) (cv$Num y_l) (cv$Num y_m) -/
theorem MAP_get_var_ho (y_m : Nat) (y_l : Nat) (y_i : spt Nat) (x_v : List Nat) :
    True →
      from_list cv.Num (MAP (get_var y_m y_l y_i) x_v) =
        cv_MAP_get_var (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_i) (cv.Num y_l) (cv.Num y_m) := by replayed

/- HOL4: T ⇒ from_list from_bvl_bvl_exp (MAP delete_var x_v) = cv_MAP_delete_var (from_list from_bvl_bvl_exp x_v) -/
theorem MAP_delete_var_ho (x_v : List bvl.exp) :
    True → from_list from_bvl_bvl_exp (MAP bvl_const.delete_var x_v) = cv_MAP_delete_var (from_list from_bvl_bvl_exp x_v) := by replayed

/- HOL4: T ⇒ from_list from_bvi_bvi_exp (MAP delete_var x_v) = cv_MAP_delete_var_1 (from_list from_bvi_bvi_exp x_v) -/
theorem MAP_delete_var_1_ho (x_v : List bvi.exp) :
    True → from_list from_bvi_bvi_exp (MAP bvi_let.delete_var x_v) = cv_MAP_delete_var_1 (from_list from_bvi_bvi_exp x_v) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (MAP const_part_to_display x_v) =
  cv_MAP_const_part_to_display (from_list from_closLang_closLang_const_part x_v) -/
theorem MAP_const_part_to_display_ho (x_v : List const_part) :
    True →
      from_list from_displayLang_displayLang_sExp (MAP const_part_to_display x_v) =
        cv_MAP_const_part_to_display (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: T ⇒
  from_list from_flatLang_flatLang_exp (MAP (compile_pat_rhs y_t y_i y_v) x_v) =
  cv_MAP_compile_pat_rhs (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
    (from_flatLang_flatLang_exp y_v) (cv$Num y_i) (from_backend_common_backend_common_tra y_t) -/
theorem MAP_compile_pat_rhs_ho (y_t : tra) (y_i : Nat) (y_v : flatLang.exp) (x_v : List (flatLang.pat × flatLang.exp)) :
    True →
      from_list from_flatLang_flatLang_exp (MAP (compile_pat_rhs y_t y_i y_v) x_v) =
        cv_MAP_compile_pat_rhs (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
          (from_flatLang_flatLang_exp y_v) (cv.Num y_i) (from_backend_common_backend_common_tra y_t) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a))) (MAP compile_part x_v) =
  cv_MAP_compile_part (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) x_v) -/
theorem MAP_compile_part_ho {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × Nat × bvi.exp × α)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a))) (MAP compile_part x_v) =
        cv_MAP_compile_part (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) x_v) := by replayed

/- HOL4: T ⇒
  from_list from_flatLang_flatLang_exp (MAP (compile_dec y_pcfg) x_v) =
  cv_MAP_compile_dec_remove_ticks_d (from_list from_flatLang_flatLang_exp x_v)
    (from_flat_pattern_flat_pattern_config y_pcfg) -/
theorem MAP_compile_dec_remove_ticks_d_ho (y_pcfg : flat_pattern.config) (x_v : List flatLang.exp) :
    True →
      from_list from_flatLang_flatLang_exp (MAP (flat_pattern.compile_dec y_pcfg) x_v) =
        cv_MAP_compile_dec_remove_ticks_d (from_list from_flatLang_flatLang_exp x_v)
          (from_flat_pattern_flat_pattern_config y_pcfg) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (MAP ast_t_to_display x_v) =
  cv_MAP_ast_t_to_display (from_list from_ast_ast_ast_t x_v) -/
theorem MAP_ast_t_to_display_ho (x_v : List ast_t) :
    True →
      from_list from_displayLang_displayLang_sExp (MAP ast_t_to_display x_v) =
        cv_MAP_ast_t_to_display (from_list from_ast_ast_ast_t x_v) := by replayed

/- HOL4: T ⇒ from_list cv$Num (MAP ($+ y_v) x_v) = cv_MAP__ (from_list cv$Num x_v) (cv$Num y_v) -/
theorem MAP___ho (y_v : Nat) (x_v : List Nat) :
    True → from_list cv.Num (MAP (HAdd.hAdd y_v) x_v) = cv_MAP__ (from_list cv.Num x_v) (cv.Num y_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
    (MAP2
       (λv4 v5.
          case v4 of
            (v6,v8,v10,v11) =>
              (v6 + num_stubs y_max_app,v8,v5,
               case v11 of
                 Metadata v12 v13 => Metadata (if v12 = «» then lookup_any v6 y_v «unknown_clos_fun» else v12) v13))
       x_v0 x_v) =
  cv_MAP2_lam_lam_pair_CASE_lam_lam (from_list from_bvl_bvl_exp x_v)
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata))) x_v0)
    (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv$Num y_max_app) -/
theorem MAP2_lam_lam_pair_CASE_lam_lam_ho (y_max_app : Nat) (y_v : spt mlstring) (x_v0 : List (Nat × Nat × closLang.exp × metadata)) (x_v : List bvl.exp) :
    True →
      from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          (MAP2
            (fun v4 v5 =>
              match v4 with
              | (v6, v7) =>
                match v7 with
                | (v8, v9) =>
                  match v9 with
                  | (_, v11) =>
                    (v6 + num_stubs y_max_app, v8, v5,
                      match v11 with
                      | .Metadata v12 v13 =>
                        Metadata (if v12 = implode [] then lookup_any v6 y_v (implode (lit "unknown_clos_fun")) else v12)
                          v13))
            x_v0 x_v) =
        cv_MAP2_lam_lam_pair_CASE_lam_lam (from_list from_bvl_bvl_exp x_v)
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
            x_v0)
          (from_sptree_sptree_spt from_mlstring_mlstring_mlstring y_v) (cv.Num y_max_app) := by replayed

/- HOL4: T ⇒
  from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP2 decide_ty x_v0 x_v) =
  cv_MAP2_decide_ty (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v) (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v0) -/
theorem MAP2_decide_ty_ho (x_v0 : List v_ty) (x_v : List v_ty) :
    True →
      from_list from_bvi_tailrec_bvi_tailrec_v_ty (MAP2 decide_ty x_v0 x_v) =
        cv_MAP2_decide_ty (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v)
          (from_list from_bvi_tailrec_bvi_tailrec_v_ty x_v0) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num from_bvl_bvl_exp) (MAP2 (code_for_recc_case y_v'³') x_v0 x_v) =
  cv_MAP2_code_for_recc_case_MAP_FS (from_list from_bvl_bvl_exp x_v) (from_list cv$Num x_v0) (cv$Num y_v'³') -/
theorem MAP2_code_for_recc_case_MAP_FS_ho (y_v''' : Nat) (x_v0 : List Nat) (x_v : List bvl.exp) :
    True →
      from_list (from_pair cv.Num from_bvl_bvl_exp) (MAP2 (code_for_recc_case y_v''') x_v0 x_v) =
        cv_MAP2_code_for_recc_case_MAP_FS (from_list from_bvl_bvl_exp x_v) (from_list cv.Num x_v0) (cv.Num y_v''') := by replayed

/- HOL4: T ⇒
  cv$Num (list_size (pair_size (λv2. v2) (λv2. v2)) x_v) =
  cv_list_size_pair_size_lam_lam (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem list_size_pair_size_lam_lam_ho (x_v : List (Nat × Nat)) :
    True →
      cv.Num (list_size (pair_size (fun v2 => v2) fun v2 => v2) x_v) =
        cv_list_size_pair_size_lam_lam (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒ cv$Num (string_size x_v) = cv_list_size_char_size (from_list from_char x_v) -/
theorem list_size_char_size_ho (x_v : List char) :
    True → cv.Num (list_size char_size x_v) = cv_list_size_char_size (from_list from_char x_v) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair
       (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))))
       (from_sptree_sptree_spt cv$Num))
    (list_mapi x_i (λv2 v3. case v3 of (v4,v6,v7) => alloc_tags (y_next.tidx + v2) v7) x_v) =
  cv_list_mapi_0_lam_lam_pair_CASE_
    (from_list
       (from_pair (from_list from_mlstring_mlstring_mlstring)
          (from_pair from_mlstring_mlstring_mlstring
             (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) x_v)
    (from_source_to_flat_source_to_flat_next_indices y_next) (cv$Num x_i) -/
theorem list_mapi_0_lam_lam_pair_CASE__ho (x_i : Nat) (y_next : next_indices) (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) :
    True →
      from_list
          (from_pair
            (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
              (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
            (from_sptree_sptree_spt cv.Num))
          (list_mapi x_i
            (fun v2 v3 =>
              match v3 with
              | (_, v5) =>
                match v5 with
                | (_, v7) => alloc_tags (next_indices.tidx y_next + v2) v7)
            x_v) =
        cv_list_mapi_0_lam_lam_pair_CASE_
          (from_list
            (from_pair (from_list from_mlstring_mlstring_mlstring)
              (from_pair from_mlstring_mlstring_mlstring
                (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)))))
            x_v)
          (from_source_to_flat_source_to_flat_next_indices y_next) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv$Num)
    (list_mapi x_i (λv1 v2. case v2 of (v3,v4) => (encode_pat v3,v1)) x_v) =
  cv_list_mapi_0_lam_lam_pair_CASE__1 (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v)
    (cv$Num x_i) -/
theorem list_mapi_0_lam_lam_pair_CASE__1_ho (x_i : Nat) (x_v : List (flatLang.pat × flatLang.exp)) :
    True →
      from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv.Num)
          (list_mapi x_i
            (fun v1 v2 =>
              match v2 with
              | (v3, _) => (encode_pat v3, v1))
            x_v) =
        cv_list_mapi_0_lam_lam_pair_CASE__1
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp)
    (list_mapi x_i (λv15 v16. (v16,Op None (BlockOp (ElemAt v15)) [y_v1'])) x_v) =
  cv_list_mapi_0_lam_lam___Op_None_ (from_list from_closLang_closLang_exp x_v) (from_closLang_closLang_exp y_v1')
    (cv$Num x_i) -/
theorem list_mapi_0_lam_lam___Op_None__ho (x_i : Nat) (y_v1' : closLang.exp) (x_v : List closLang.exp) :
    True →
      from_list (from_pair from_closLang_closLang_exp from_closLang_closLang_exp)
          (list_mapi x_i (fun v15 v16 => (v16, closLang.Op None (BlockOp (ElemAt v15)) [y_v1'])) x_v) =
        cv_list_mapi_0_lam_lam___Op_None_ (from_list from_closLang_closLang_exp x_v) (from_closLang_closLang_exp y_v1')
          (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (list_mapi x_i (λv2 v3. (v3,v2)) x_v) =
  cv_list_mapi_0_lam_lam__ (from_list cv$Num x_v) (cv$Num x_i) -/
theorem list_mapi_0_lam_lam___ho (x_i : Nat) (x_v : List Nat) :
    True →
      from_list (from_pair cv.Num cv.Num) (list_mapi x_i (fun v2 v3 => (v3, v2)) x_v) =
        cv_list_mapi_0_lam_lam__ (from_list cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)
    (list_mapi x_i (λv10 v11. (v11,App y_t (El v10) [y_v1'])) x_v) =
  cv_list_mapi_0_lam_lam___App_El_C (from_list from_flatLang_flatLang_pat x_v) (from_flatLang_flatLang_exp y_v1')
    (from_backend_common_backend_common_tra y_t) (cv$Num x_i) -/
theorem list_mapi_0_lam_lam___App_El_C_ho (x_i : Nat) (y_t : tra) (y_v1' : flatLang.exp) (x_v : List flatLang.pat) :
    True →
      from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp)
          (list_mapi x_i (fun v10 v11 => (v11, flatLang.App y_t (flatLang.El v10) [y_v1'])) x_v) =
        cv_list_mapi_0_lam_lam___App_El_C (from_list from_flatLang_flatLang_pat x_v) (from_flatLang_flatLang_exp y_v1')
          (from_backend_common_backend_common_tra y_t) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_closLang_closLang_exp (genlist x_i (Var y_t) x_v) =
  cv_genlist_0_Var_LENGTH (cv$Num x_v) (from_backend_common_backend_common_tra y_t) (cv$Num x_i) -/
theorem genlist_0_Var_LENGTH_ho (x_i : Nat) (y_t : tra) (x_v : Nat) :
    True →
      from_list from_closLang_closLang_exp (genlist x_i (closLang.Var y_t) x_v) =
        cv_genlist_0_Var_LENGTH (cv.Num x_v) (from_backend_common_backend_common_tra y_t) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_list from_bvl_bvl_exp (genlist x_i Var x_v) = cv_genlist_0_Var_LENGTH_1 (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_Var_LENGTH_1_ho (x_i : Nat) (x_v : Nat) :
    True → from_list from_bvl_bvl_exp (genlist x_i bvl.Var x_v) = cv_genlist_0_Var_LENGTH_1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_list from_bvi_bvi_exp (genlist x_i Var x_v) = cv_genlist_0_Var (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_Var_ho (x_i : Nat) (x_v : Nat) :
    True → from_list from_bvi_bvi_exp (genlist x_i bvi.Var x_v) = cv_genlist_0_Var (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_list from_bvi_bvi_exp (genlist x_i (λv0. Var v0) x_v) = cv_genlist_0_lam_Var (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_Var_ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvi_bvi_exp (genlist x_i (fun v0 => bvi.Var v0) x_v) = cv_genlist_0_lam_Var (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv1. Var (v1 + 2 + y_y_n − y_x_i)) x_v) =
  cv_genlist_0_lam_Var_______2___1 (cv$Num x_v) (cv$Num y_x_i) (cv$Num y_y_n) (cv$Num x_i) -/
theorem genlist_0_lam_Var_______2___1_ho (x_i : Nat) (y_y_n : Nat) (y_x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v1 => bvl.Var (v1 + 2 + y_y_n - y_x_i)) x_v) =
        cv_genlist_0_lam_Var_______2___1 (cv.Num x_v) (cv.Num y_x_i) (cv.Num y_y_n) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv1. Var (v1 + 3)) x_v) =
  cv_genlist_0_lam_Var___3__ (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_Var___3___ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v1 => bvl.Var (v1 + 3)) x_v) =
        cv_genlist_0_lam_Var___3__ (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv0. Var (v0 + 2)) x_v) =
  cv_genlist_0_lam_Var___2___1 (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_Var___2___1_ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v0 => bvl.Var (v0 + 2)) x_v) =
        cv_genlist_0_lam_Var___2___1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv0. Var (v0 + 1)) x_v) =
  cv_genlist_0_lam_Var___1___1 (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_Var___1___1_ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v0 => bvl.Var (v0 + 1)) x_v) =
        cv_genlist_0_lam_Var___1___1 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv0. mk_elem_at (Var (y_total_args − y_prev_args + 1)) (v0 + 3)) x_v) =
  cv_genlist_0_lam_Op_BlockOp_ElemA (cv$Num x_v) (cv$Num y_prev_args) (cv$Num y_total_args) (cv$Num x_i) -/
theorem genlist_0_lam_Op_BlockOp_ElemA_ho (x_i : Nat) (y_total_args : Nat) (y_prev_args : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp
          (genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt (v0 + 3))) [bvl.Var (y_total_args - y_prev_args + 1)]) x_v) =
        cv_genlist_0_lam_Op_BlockOp_ElemA (cv.Num x_v) (cv.Num y_prev_args) (cv.Num y_total_args) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv0. mk_elem_at (Var 0) v0) x_v) =
  cv_genlist_0_lam_Op_BlockOp_ElemA_2 (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_Op_BlockOp_ElemA_2_ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt v0)) [bvl.Var 0]) x_v) =
        cv_genlist_0_lam_Op_BlockOp_ElemA_2 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv0. mk_elem_at y_cl (v0 + 2)) x_v) =
  cv_genlist_0_lam_Op_BlockOp_ElemA_1 (cv$Num x_v) (from_bvl_bvl_exp y_cl) (cv$Num x_i) -/
theorem genlist_0_lam_Op_BlockOp_ElemA_1_ho (x_i : Nat) (y_cl : bvl.exp) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt (v0 + 2))) [y_cl]) x_v) =
        cv_genlist_0_lam_Op_BlockOp_ElemA_1 (cv.Num x_v) (from_bvl_bvl_exp y_cl) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp
    (genlist x_i
       (λv0.
          Op (BlockOp (Cons tuple_tag))
            (REVERSE (genlist 0 (λv1. mk_label (partial_app_fn_location y_max_app v0 v1)) v0))) x_v) =
  cv_genlist_0_lam_Op_BlockOp_Cons_ (cv$Num x_v) (cv$Num y_max_app) (cv$Num x_i) -/
theorem genlist_0_lam_Op_BlockOp_Cons__ho (x_i : Nat) (y_max_app : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp
          (genlist x_i
            (fun v0 =>
              bvl.Op (BlockOp (Cons tuple_tag))
                (REVERSE (genlist 0 (fun v1 => mk_label (partial_app_fn_location y_max_app v0 v1)) v0)))
            x_v) =
        cv_genlist_0_lam_Op_BlockOp_Cons_ (cv.Num x_v) (cv.Num y_max_app) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp (genlist x_i (λv1. mk_label (partial_app_fn_location y_y_max_app y_x_i v1)) x_v) =
  cv_genlist_0_lam_mk_label_partial (cv$Num x_v) (cv$Num y_x_i) (cv$Num y_y_max_app) (cv$Num x_i) -/
theorem genlist_0_lam_mk_label_partial_ho (x_i : Nat) (y_y_max_app : Nat) (y_x_i : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp (genlist x_i (fun v1 => mk_label (partial_app_fn_location y_y_max_app y_x_i v1)) x_v) =
        cv_genlist_0_lam_mk_label_partial (cv.Num x_v) (cv.Num y_x_i) (cv.Num y_y_max_app) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp
    (genlist x_i (λv3. (let v4 = ALOOKUP y_v' v3 in case v4 of NONE => Op (IntOp (Const 0)) [] | SOME v5 => Var v5)) x_v) =
  cv_genlist_0_lam_LET_lam_option_C (cv$Num x_v) (from_list (from_pair cv$Num cv$Num) y_v') (cv$Num x_i) -/
theorem genlist_0_lam_LET_lam_option_C_ho (x_i : Nat) (y_v' : List (Nat × Nat)) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp
          (genlist x_i
            (fun v3 =>
              let v4 := ALOOKUP y_v' v3;
              match v4 with
              | none => bvl.Op (IntOp (Const (int_of_num 0))) []
              | some v5 => bvl.Var v5)
            x_v) =
        cv_genlist_0_lam_LET_lam_option_C (cv.Num x_v) (from_list (from_pair cv.Num cv.Num) y_v') (cv.Num x_i) := by replayed_kernel

/- HOL4: T ⇒
  from_list from_bvl_bvl_exp
    (genlist x_i
       (λv0.
          Let
            [Call v0 NONE
               (genlist 0 (λv1. Var (v1 + 2 + y_n − v0)) (v0 + 1) ++ [Var (y_n + 3)] ++ [mk_elem_at (Var (y_n + 3)) 0])]
            (mk_cl_call (Var 0) (genlist 0 (λv1. Var (v1 + 3)) (y_n − v0)))) x_v) =
  cv_genlist_0_lam_Let_CONS_Call_NO (cv$Num x_v) (cv$Num y_n) (cv$Num x_i) -/
theorem genlist_0_lam_Let_CONS_Call_NO_ho (x_i : Nat) (y_n : Nat) (x_v : Nat) :
    True →
      from_list from_bvl_bvl_exp
          (genlist x_i
            (fun v0 =>
              bvl.Let
                [Call v0 none
                    (APPEND (APPEND (genlist 0 (fun v1 => bvl.Var (v1 + 2 + y_n - v0)) (v0 + 1)) [bvl.Var (y_n + 3)])
                      [bvl.Op (BlockOp (ElemAt 0)) [bvl.Var (y_n + 3)]])]
                (mk_cl_call (bvl.Var 0) (genlist 0 (fun v1 => bvl.Var (v1 + 3)) (y_n - v0))))
            x_v) =
        cv_genlist_0_lam_Let_CONS_Call_NO (cv.Num x_v) (cv.Num y_n) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_list (from_pair cv$Num from_bvl_bvl_exp))
    (genlist x_i (λv0. genlist 0 (λv1. (v0 − v1 + 1,generate_partial_app_closure_fn v0 v1)) v0) x_v) =
  cv_genlist_0_lam_genlist_0_lam___ (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam_genlist_0_lam____ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list (from_list (from_pair cv.Num from_bvl_bvl_exp))
          (genlist x_i (fun v0 => genlist 0 (fun v1 => (v0 - v1 + 1, generate_partial_app_closure_fn v0 v1)) v0) x_v) =
        cv_genlist_0_lam_genlist_0_lam___ (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list from_displayLang_displayLang_sExp (genlist x_i (λv5. display_num_as_varn (y_h + v5)) x_v) =
  cv_genlist_0_lam_display_num_as_v (cv$Num x_v) (cv$Num y_h) (cv$Num x_i) -/
theorem genlist_0_lam_display_num_as_v_ho (x_i : Nat) (y_h : Nat) (x_v : Nat) :
    True →
      from_list from_displayLang_displayLang_sExp (genlist x_i (fun v5 => display_num_as_varn (y_h + v5)) x_v) =
        cv_genlist_0_lam_display_num_as_v (cv.Num x_v) (cv.Num y_h) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (genlist x_i (λv10. y_v1' + v10) x_v) = cv_genlist_0_lam__ (cv$Num x_v) (cv$Num y_v1') (cv$Num x_i) -/
theorem genlist_0_lam___ho (x_i : Nat) (y_v1' : Nat) (x_v : Nat) :
    True →
      from_list cv.Num (genlist x_i (fun v10 => y_v1' + v10) x_v) =
        cv_genlist_0_lam__ (cv.Num x_v) (cv.Num y_v1') (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num from_bvl_bvl_exp)
    (genlist x_i (λv1. (y_x_i − v1 + 1,generate_partial_app_closure_fn y_x_i v1)) x_v) =
  cv_genlist_0_lam_______1_generate (cv$Num x_v) (cv$Num y_x_i) (cv$Num x_i) -/
theorem genlist_0_lam_______1_generate_ho (x_i : Nat) (y_x_i : Nat) (x_v : Nat) :
    True →
      from_list (from_pair cv.Num from_bvl_bvl_exp)
          (genlist x_i (fun v1 => (y_x_i - v1 + 1, generate_partial_app_closure_fn y_x_i v1)) x_v) =
        cv_genlist_0_lam_______1_generate (cv.Num x_v) (cv.Num y_x_i) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num from_bvl_bvl_exp) (genlist x_i (λv0. (v0 + 2,generate_generic_app y_max_app v0)) x_v) =
  cv_genlist_0_lam_____2_generate_g (cv$Num x_v) (cv$Num y_max_app) (cv$Num x_i) -/
theorem genlist_0_lam_____2_generate_g_ho (x_i : Nat) (y_max_app : Nat) (x_v : Nat) :
    True →
      from_list (from_pair cv.Num from_bvl_bvl_exp)
          (genlist x_i (fun v0 => (v0 + 2, generate_generic_app y_max_app v0)) x_v) =
        cv_genlist_0_lam_____2_generate_g (cv.Num x_v) (cv.Num y_max_app) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_list cv$Num (genlist x_i I x_v) = cv_genlist_0_I (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_I_ho (x_i : Nat) (x_v : Nat) :
    True → from_list cv.Num (genlist x_i I x_v) = cv_genlist_0_I (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_bvl_bvl_exp (FUNPOW Tick x_v x_x) = cv_FUNPOW_Tick (from_bvl_bvl_exp x_x) (cv$Num x_v) -/
theorem FUNPOW_Tick_ho (x_v : Nat) (x_x : bvl.exp) :
    True → from_bvl_bvl_exp (FUNPOW bvl.Tick x_v x_x) = cv_FUNPOW_Tick (from_bvl_bvl_exp x_x) (cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_dataLang_dataLang_prog (FUNPOW (Seq Tick) x_v x_x) =
  cv_FUNPOW_Seq_Tick (from_dataLang_dataLang_prog x_x) (cv$Num x_v) -/
theorem FUNPOW_Seq_Tick_ho (x_v : Nat) (x_x : dataLang.prog) :
    True →
      from_dataLang_dataLang_prog (FUNPOW (dataLang.Seq dataLang.Tick) x_v x_x) =
        cv_FUNPOW_Seq_Tick (from_dataLang_dataLang_prog x_x) (cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_flatLang_flatLang_exp (FOLDR (Let None NONE) x_e x_v) =
  cv_FOLDR_Let_None_NONE_App_None_S (from_list from_flatLang_flatLang_exp x_v) (from_flatLang_flatLang_exp x_e) -/
theorem FOLDR_Let_None_NONE_App_None_S_ho (x_e : flatLang.exp) (x_v : List flatLang.exp) :
    True →
      from_flatLang_flatLang_exp (FOLDR (flatLang.Let None none) x_e x_v) =
        cv_FOLDR_Let_None_NONE_App_None_S (from_list from_flatLang_flatLang_exp x_v) (from_flatLang_flatLang_exp x_e) := by replayed

/- HOL4: T ⇒
  from_namespace_namespace_namespace f_a f_b f_c (FOLDR (λv0 v1. case v0 of (v2,v3) => nsBind v2 v3 v1) x_e x_v) =
  cv_FOLDR_lam_lam_pair_CASE_lam_la (from_list (from_pair f_b f_c) x_v)
    (from_namespace_namespace_namespace f_a f_b f_c x_e) -/
theorem FOLDR_lam_lam_pair_CASE_lam_la_ho {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (x_e : «namespace».namespace α β γ) (x_v : List (β × γ)) :
    True →
      from_namespace_namespace_namespace f_a f_b f_c
          (FOLDR
            (fun v0 v1 =>
              match v0 with
              | (v2, v3) => «namespace».nsBind v2 v3 v1)
            x_e x_v) =
        cv_FOLDR_lam_lam_pair_CASE_lam_la (from_list (from_pair f_b f_c) x_v)
          (from_namespace_namespace_namespace f_a f_b f_c x_e) := by replayed

/- HOL4: T ⇒
  from_flatLang_flatLang_exp
    (FOLDR (λv17 v22. Let y_v1 (SOME (SND (FST v17))) (App y_v1 (El (FST (FST v17))) [y_v1'']) v22) x_e x_v) =
  cv_FOLDR_lam_lam_Let_SOME_SND_FST
    (from_list
       (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp))) x_v)
    (from_flatLang_flatLang_exp x_e) (from_flatLang_flatLang_exp y_v1'') (from_backend_common_backend_common_tra y_v1) -/
theorem FOLDR_lam_lam_Let_SOME_SND_FST_ho (y_v1 : tra) (y_v1'' : flatLang.exp) (x_e : flatLang.exp) (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) :
    True →
      from_flatLang_flatLang_exp
          (FOLDR
            (fun v17 v22 =>
              flatLang.Let y_v1 (some (Prod.snd (Prod.fst v17)))
                (flatLang.App y_v1 (flatLang.El (Prod.fst (Prod.fst v17))) [y_v1'']) v22)
            x_e x_v) =
        cv_FOLDR_lam_lam_Let_SOME_SND_FST
          (from_list
            (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
              (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
            x_v)
          (from_flatLang_flatLang_exp x_e) (from_flatLang_flatLang_exp y_v1'')
          (from_backend_common_backend_common_tra y_v1) := by replayed

/- HOL4: T ⇒
  from_db_vars_db_vars_db_var_set (FOLDL (λv0 v1. Union (Var v1) v0) x_e x_v) =
  cv_FOLDL_lam_lam_Union_Var_Empty (from_list cv$Num x_v) (from_db_vars_db_vars_db_var_set x_e) -/
theorem FOLDL_lam_lam_Union_Var_Empty_ho (x_e : db_var_set) (x_v : List Nat) :
    True →
      from_db_vars_db_vars_db_var_set (FOLDL (fun v0 v1 => db_vars.Union (db_vars.Var v1) v0) x_e x_v) =
        cv_FOLDL_lam_lam_Union_Var_Empty (from_list cv.Num x_v) (from_db_vars_db_vars_db_var_set x_e) := by replayed

/- HOL4: T ⇒
  from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))
    (FOLDL (λv3 v4. case v4 of (v5,v6) => nsAppend v5 v3) x_e x_v) =
  cv_FOLDL_lam_lam_pair_CASE_lam_la'
    (from_list
       (from_pair
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
             (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))))
          (from_sptree_sptree_spt cv$Num)) x_v)
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_e) -/
theorem FOLDL_lam_lam_pair_CASE_lam_la_ho (x_e : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat)))) (x_v : List («namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) × spt Nat)) :
    True →
      from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
          (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))))
          (FOLDL
            (fun v3 v4 =>
              match v4 with
              | (v5, _) => «namespace».nsAppend v5 v3)
            x_e x_v) =
        cv_FOLDL_lam_lam_pair_CASE_lam_la'
          (from_list
            (from_pair
              (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
              (from_sptree_sptree_spt cv.Num))
            x_v)
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
            (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_e) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (FILTER (λv1. IS_SOME (lookup v1 y_fvs)) x_v) =
  cv_FILTER_lam_IS_SOME_lookup (from_list cv$Num x_v) (from_sptree_sptree_spt f_a y_fvs) -/
theorem FILTER_lam_IS_SOME_lookup_ho {α : Type} [Nonempty α] (y_fvs : spt α) (x_v : List Nat) (f_a : α → cv) :
    True →
      from_list cv.Num (FILTER (fun v1 => IS_SOME (lookup v1 y_fvs)) x_v) =
        cv_FILTER_lam_IS_SOME_lookup (from_list cv.Num x_v) (from_sptree_sptree_spt f_a y_fvs) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
       (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp)))
    (FILTER (λv16. IS_SOME (lookup (FST (SND (SND v16))) (FST y_v))) x_v) =
  cv_FILTER_lam_IS_SOME_lookup_FST_
    (from_list
       (from_pair (from_pair cv$Num from_mlstring_mlstring_mlstring)
          (from_pair from_flatLang_flatLang_pat (from_pair cv$Num from_flatLang_flatLang_exp))) x_v)
    (from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp y_v) -/
theorem FILTER_lam_IS_SOME_lookup_FST__ho (y_v : spt Unit × flatLang.exp) (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) :
    True →
      from_list
          (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
            (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
          (FILTER (fun v16 => IS_SOME (lookup (Prod.fst (Prod.snd (Prod.snd v16))) (Prod.fst y_v))) x_v) =
        cv_FILTER_lam_IS_SOME_lookup_FST_
          (from_list
            (from_pair (from_pair cv.Num from_mlstring_mlstring_mlstring)
              (from_pair from_flatLang_flatLang_pat (from_pair cv.Num from_flatLang_flatLang_exp)))
            x_v)
          (from_pair (from_sptree_sptree_spt from_unit) from_flatLang_flatLang_exp y_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER (λv1. ¬is_const_row v1) x_v) =
  cv_FILTER_lam___is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem FILTER_lam___is_const_row_ho {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (pattern_semantics.pat × α)) :
    True →
      from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER (fun v1 => ¬is_const_row v1) x_v) =
        cv_FILTER_lam___is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: T ⇒ from_list cv$Num (FILTER (λv7. v7 < y_v) x_v) = cv_FILTER_lam__ (from_list cv$Num x_v) (cv$Num y_v) -/
theorem FILTER_lam___ho (y_v : Nat) (x_v : List Nat) :
    True → from_list cv.Num (FILTER (fun v7 => v7 < y_v) x_v) = cv_FILTER_lam__ (from_list cv.Num x_v) (cv.Num y_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER is_const_row x_v) =
  cv_FILTER_is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem FILTER_is_const_row_ho {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (pattern_semantics.pat × α)) :
    True →
      from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (FILTER is_const_row x_v) =
        cv_FILTER_is_const_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: T ⇒ b2c (EXISTS total_pat x_v) = cv_EXISTS_total_pat_MAP_FST (from_list from_ast_ast_pat x_v) -/
theorem EXISTS_total_pat_MAP_FST_ho (x_v : List ast.pat) :
    True → b2c (EXISTS total_pat x_v) = cv_EXISTS_total_pat_MAP_FST (from_list from_ast_ast_pat x_v) := by replayed

/- HOL4: T ⇒
  b2c (EXISTS (λv10. case v10 of (v11,v13,v15,v17,v18) => v17) x_v) =
  cv_EXISTS_lam_pair_CASE_lam_lam_p
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair b2c from_flatLang_flatLang_exp)))) x_v) -/
theorem EXISTS_lam_pair_CASE_lam_lam_p_ho (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) :
    True →
      b2c
          (EXISTS
            (fun v10 =>
              match v10 with
              | (_, v12) =>
                match v12 with
                | (_, v14) =>
                  match v14 with
                  | (_, v16) =>
                    match v16 with
                    | (v17, _) => v17)
            x_v) =
        cv_EXISTS_lam_pair_CASE_lam_lam_p
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair b2c from_flatLang_flatLang_exp))))
            x_v) := by replayed

/- HOL4: T ⇒ b2c (EXISTS (is_rec y_loc) x_v) = cv_EXISTS_is_rec (from_list from_bvi_bvi_exp x_v) (cv$Num y_loc) -/
theorem EXISTS_is_rec_ho (y_loc : Nat) (x_v : List bvi.exp) :
    True → b2c (EXISTS (is_rec y_loc) x_v) = cv_EXISTS_is_rec (from_list from_bvi_bvi_exp x_v) (cv.Num y_loc) := by replayed

/- HOL4: T ⇒
  b2c (EXISTS is_Or_row x_v) =
  cv_EXISTS_is_Or_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) -/
theorem EXISTS_is_Or_row_ho {α : Type} [Nonempty α] (x_v : List (pattern_semantics.pat × α)) (f_a : α → cv) :
    True →
      b2c (EXISTS is_Or_row x_v) =
        cv_EXISTS_is_Or_row (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) x_v) := by replayed

/- HOL4: T ⇒
  b2c (EVERY (λ(v10,v11). case v10 of (v12,v13) => closed (Fn «» NONE NONE v12 v11)) x_v) =
  cv_EVERY_UNCURRY_lam_lam_pair_CAS
    (from_list (from_pair (from_pair cv$Num from_closLang_closLang_exp) from_closLang_closLang_exp) x_v) -/
theorem EVERY_UNCURRY_lam_lam_pair_CAS_ho (x_v : List ((Nat × closLang.exp) × closLang.exp)) :
    True →
      b2c
          (EVERY
            (fun (v10, v11) =>
              match v10 with
              | (v12, _) => clos_call.closed (Fn (implode []) none none v12 v11))
            x_v) =
        cv_EVERY_UNCURRY_lam_lam_pair_CAS
          (from_list (from_pair (from_pair cv.Num from_closLang_closLang_exp) from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: T ⇒ b2c (EVERY pure x_v) = cv_EVERY_pure (from_list from_closLang_closLang_exp x_v) -/
theorem EVERY_pure_ho (x_v : List closLang.exp) :
    True → b2c (EVERY closLang.pure x_v) = cv_EVERY_pure (from_list from_closLang_closLang_exp x_v) := by replayed

/- HOL4: T ⇒ b2c (EVERY (pure_exp y_m) x_v) = cv_EVERY_pure_exp (from_list from_bvi_bvi_exp x_v) (cv$Num y_m) -/
theorem EVERY_pure_exp_ho (y_m : Nat) (x_v : List bvi.exp) :
    True → b2c (EVERY (bvi_tmc.pure_exp y_m) x_v) = cv_EVERY_pure_exp (from_list from_bvi_bvi_exp x_v) (cv.Num y_m) := by replayed

/- HOL4: T ⇒
  b2c (EVERY (λv2. case v2 of (v3,v5,v6) => ¬is_used y_used v3) x_v) =
  cv_EVERY_lam_pair_CASE_lam_lam_pa
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       x_v) (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) -/
theorem EVERY_lam_pair_CASE_lam_lam_pa_ho (y_used : fmap mlstring Unit × long_names) (x_v : List (mlstring × mlstring × ast.exp)) :
    True →
      b2c
          (EVERY
            (fun v2 =>
              match v2 with
              | (v3, v4) =>
                match v4 with
                | (_, _) => ¬is_used y_used v3)
            x_v) =
        cv_EVERY_lam_pair_CASE_lam_lam_pa
          (from_list
            (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)) x_v)
          (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) := by replayed

/- HOL4: T ⇒
  b2c (EVERY (λv3. ¬is_used y_used v3) x_v) =
  cv_EVERY_lam___is_used_pat_bindin (from_list from_mlstring_mlstring_mlstring x_v)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) -/
theorem EVERY_lam___is_used_pat_bindin_ho (y_used : fmap mlstring Unit × long_names) (x_v : List mlstring) :
    True →
      b2c (EVERY (fun v3 => ¬is_used y_used v3) x_v) =
        cv_EVERY_lam___is_used_pat_bindin (from_list from_mlstring_mlstring_mlstring x_v)
          (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names y_used) := by replayed

/- HOL4: T ⇒
  from_option from_closLang_closLang_const_part (dest_Op_Nil dest_Constant x_x) =
  cv_dest_Op_Nil_dest_Constant (from_closLang_closLang_exp x_x) -/
theorem dest_Op_Nil_dest_Constant_ho (x_x : closLang.exp) :
    True →
      from_option from_closLang_closLang_const_part (dest_Op_Nil clos_op.dest_Constant x_x) =
        cv_dest_Op_Nil_dest_Constant (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: T ⇒ from_option from_int (dest_Op_Nil dest_Const x_x) = cv_dest_Op_Nil_dest_Const (from_closLang_closLang_exp x_x) -/
theorem dest_Op_Nil_dest_Const_ho (x_x : closLang.exp) :
    True → from_option from_int (dest_Op_Nil dest_Const x_x) = cv_dest_Op_Nil_dest_Const (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: T ⇒ from_option cv$Num (dest_Op_Nil dest_Cons x_x) = cv_dest_Op_Nil_dest_Cons (from_closLang_closLang_exp x_x) -/
theorem dest_Op_Nil_dest_Cons_ho (x_x : closLang.exp) :
    True →
      from_option cv.Num (dest_Op_Nil clos_op.dest_Cons x_x) = cv_dest_Op_Nil_dest_Cons (from_closLang_closLang_exp x_x) := by replayed

/- HOL4: T ⇒
  from_option (from_pair from_closLang_closLang_const_part (from_list from_closLang_closLang_exp))
    (dest_Op dest_Constant x_v) = cv_dest_Op_dest_Constant (from_closLang_closLang_exp x_v) -/
theorem dest_Op_dest_Constant_ho (x_v : closLang.exp) :
    True →
      from_option (from_pair from_closLang_closLang_const_part (from_list from_closLang_closLang_exp))
          (dest_Op clos_op.dest_Constant x_v) =
        cv_dest_Op_dest_Constant (from_closLang_closLang_exp x_v) := by replayed

/- HOL4: T ⇒
  from_option (from_pair from_int (from_list from_closLang_closLang_exp)) (dest_Op dest_Const x_v) =
  cv_dest_Op_dest_Const (from_closLang_closLang_exp x_v) -/
theorem dest_Op_dest_Const_ho (x_v : closLang.exp) :
    True →
      from_option (from_pair from_int (from_list from_closLang_closLang_exp)) (dest_Op dest_Const x_v) =
        cv_dest_Op_dest_Const (from_closLang_closLang_exp x_v) := by replayed

/- HOL4: T ⇒
  from_option (from_pair cv$Num (from_list from_closLang_closLang_exp)) (dest_Op dest_Cons x_v) =
  cv_dest_Op_dest_Cons (from_closLang_closLang_exp x_v) -/
theorem dest_Op_dest_Cons_ho (x_v : closLang.exp) :
    True →
      from_option (from_pair cv.Num (from_list from_closLang_closLang_exp)) (dest_Op clos_op.dest_Cons x_v) =
        cv_dest_Op_dest_Cons (from_closLang_closLang_exp x_v) := by replayed

/- HOL4: cv$Num word_num_stubs = cv$Num 7 -/
theorem cv_word_num_stubs_thm : cv.Num word_num_stubs = cv.Num 7 := by replayed

/- HOL4: cv$Num tuple_tag = cv$Num 0 -/
theorem cv_tuple_tag_thm : cv.Num tuple_tag = cv.Num 0 := by replayed

/- HOL4: cv$Num true_tag = cv$Num 1 -/
theorem cv_true_tag_thm : cv.Num true_tag = cv.Num 1 := by replayed

/- HOL4: cv$Num ToListByte_location = cv$Num 72 -/
theorem cv_ToListByte_location_thm : cv.Num ToListByte_location = cv.Num 72 := by replayed

/- HOL4: cv$Num SumListLength_location = cv$Num 73 -/
theorem cv_SumListLength_location_thm : cv.Num SumListLength_location = cv.Num 73 := by replayed

/- HOL4: cv$Num subscript_tag = cv$Num 3 -/
theorem cv_subscript_tag_thm : cv.Num subscript_tag = cv.Num 3 := by replayed

/- HOL4: cv$Num (char_size c) = cv_string_char_size (from_char c) -/
theorem cv_string_char_size_thm (c : char) : cv.Num (char_size c) = cv_string_char_size (from_char c) := by replayed

/- HOL4: cv$Num stack_num_stubs = cv$Num 5 -/
theorem cv_stack_num_stubs_thm : cv.Num stack_num_stubs = cv.Num 5 := by replayed

/- HOL4: from_sptree_sptree_spt f_a (spt_fold_union acc v) =
  cv_spt_fold_union (from_sptree_sptree_spt f_a acc) (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) v) -/
theorem cv_spt_fold_union_thm {α : Type} [Nonempty α] (f_a : α → cv) (acc : spt α) (v : spt (spt α)) :
    from_sptree_sptree_spt f_a (spt_fold_union acc v) =
      cv_spt_fold_union (from_sptree_sptree_spt f_a acc) (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) v) := by replayed

/- HOL4: spt_closure_closure_spt_pre reachable tree ⇒
  from_sptree_sptree_spt from_unit (closure_spt reachable tree) =
  cv_spt_closure_closure_spt (from_sptree_sptree_spt from_unit reachable)
    (from_sptree_sptree_spt (from_sptree_sptree_spt from_unit) tree) -/
theorem cv_spt_closure_closure_spt_thm (reachable : spt Unit) (tree : spt (spt Unit)) :
    spt_closure_closure_spt_pre reachable tree →
      from_sptree_sptree_spt from_unit (closure_spt reachable tree) =
        cv_spt_closure_closure_spt (from_sptree_sptree_spt from_unit reachable)
          (from_sptree_sptree_spt (from_sptree_sptree_spt from_unit) tree) := by replayed

/- HOL4: from_list from_ast_ast_dec (compile p) = cv_source_to_source_compile (from_list from_ast_ast_dec p) -/
theorem cv_source_to_source_compile_thm (p : List dec) :
    from_list from_ast_ast_dec (source_to_source.compile p) = cv_source_to_source_compile (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_option (from_pair f_a (from_option f_b)) (type_group_id_type v) =
  cv_source_to_flat_type_group_id_type (from_option (from_pair f_a (from_option (from_pair f_b f_c))) v) -/
theorem cv_source_to_flat_type_group_id_type_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (v : Option (α × Option (β × γ))) (f_c : γ → cv) :
    from_option (from_pair f_a (from_option f_b)) (type_group_id_type v) =
      cv_source_to_flat_type_group_id_type (from_option (from_pair f_a (from_option (from_pair f_b f_c))) v) := by replayed

/- HOL4: from_flatLang_flatLang_exp (tick_n n e) = cv_source_to_flat_tick_n (cv$Num n) (from_flatLang_flatLang_exp e) -/
theorem cv_source_to_flat_tick_n_thm (n : Nat) (e : flatLang.exp) :
    from_flatLang_flatLang_exp (tick_n n e) = cv_source_to_flat_tick_n (cv.Num n) (from_flatLang_flatLang_exp e) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring str_sep = cv_source_to_flat_str_sep (cv$Num 0) -/
theorem cv_source_to_flat_str_sep_thm :
    from_mlstring_mlstring_mlstring str_sep = cv_source_to_flat_str_sep (cv.Num 0) := by replayed

/- HOL4: from_option
    (from_pair from_mlstring_mlstring_mlstring
       (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring)) (simple_dlet p e) =
  cv_source_to_flat_simple_dlet (from_ast_ast_pat p) (from_ast_ast_exp e) -/
theorem cv_source_to_flat_simple_dlet_thm (p : ast.pat) (e : ast.exp) :
    from_option
        (from_pair from_mlstring_mlstring_mlstring
          (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring))
        (simple_dlet p e) =
      cv_source_to_flat_simple_dlet (from_ast_ast_pat p) (from_ast_ast_exp e) := by replayed

/- HOL4: cv$Num v.vidx =
  cv_source_to_flat_recordtype.next_indices.seldef.vidx (from_source_to_flat_source_to_flat_next_indices v) -/
theorem cv_source_to_flat_recordtype_next_indices_seldef_vidx_thm (v : next_indices) :
    cv.Num (next_indices.vidx v) =
      cv_source_to_flat_recordtype.next_indices.seldef.vidx (from_source_to_flat_source_to_flat_next_indices v) := by replayed

/- HOL4: cv$Num v.tidx =
  cv_source_to_flat_recordtype.next_indices.seldef.tidx (from_source_to_flat_source_to_flat_next_indices v) -/
theorem cv_source_to_flat_recordtype_next_indices_seldef_tidx_thm (v : next_indices) :
    cv.Num (next_indices.tidx v) =
      cv_source_to_flat_recordtype.next_indices.seldef.tidx (from_source_to_flat_source_to_flat_next_indices v) := by replayed

/- HOL4: cv$Num v.eidx =
  cv_source_to_flat_recordtype.next_indices.seldef.eidx (from_source_to_flat_source_to_flat_next_indices v) -/
theorem cv_source_to_flat_recordtype_next_indices_seldef_eidx_thm (v : next_indices) :
    cv.Num (next_indices.eidx v) =
      cv_source_to_flat_recordtype.next_indices.seldef.eidx (from_source_to_flat_source_to_flat_next_indices v) := by replayed

/- HOL4: cv$Num v.next =
  cv_source_to_flat_recordtype.environment_store.seldef.next (from_source_to_flat_source_to_flat_environment_store v) -/
theorem cv_source_to_flat_recordtype_environment_store_seldef_next_thm (v : environment_store) :
    cv.Num (environment_store.next v) =
      cv_source_to_flat_recordtype.environment_store.seldef.next (from_source_to_flat_source_to_flat_environment_store v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) v.env_gens =
  cv_source_to_flat_recordtype.environment_store.seldef.env_gens
    (from_source_to_flat_source_to_flat_environment_store v) -/
theorem cv_source_to_flat_recordtype_environment_store_seldef_env_gens_thm (v : environment_store) :
    from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)
        (environment_store.env_gens v) =
      cv_source_to_flat_recordtype.environment_store.seldef.env_gens
        (from_source_to_flat_source_to_flat_environment_store v) := by replayed

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
    from_source_to_flat_source_to_flat_var_name v.v =
  cv_source_to_flat_recordtype.environment.seldef.v (from_source_to_flat_source_to_flat_environment v) -/
theorem cv_source_to_flat_recordtype_environment_seldef_v_thm (v : environment) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        from_source_to_flat_source_to_flat_var_name (environment.v v) =
      cv_source_to_flat_recordtype.environment.seldef.v (from_source_to_flat_source_to_flat_environment v) := by replayed

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) v.c =
  cv_source_to_flat_recordtype.environment.seldef.c (from_source_to_flat_source_to_flat_environment v) -/
theorem cv_source_to_flat_recordtype_environment_seldef_c_thm (v : environment) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) (environment.c v) =
      cv_source_to_flat_recordtype.environment.seldef.c (from_source_to_flat_source_to_flat_environment v) := by replayed

/- HOL4: cv$Num v.next =
  cv_source_to_flat_recordtype.environment_generation_store.seldef.next
    (from_source_to_flat_source_to_flat_environment_generation_store v) -/
theorem cv_source_to_flat_recordtype_environment_generation_store_seldef_next_thm (v : environment_generation_store) :
    cv.Num (environment_generation_store.next v) =
      cv_source_to_flat_recordtype.environment_generation_store.seldef.next
        (from_source_to_flat_source_to_flat_environment_generation_store v) := by replayed

/- HOL4: cv$Num v.generation =
  cv_source_to_flat_recordtype.environment_generation_store.seldef.generation
    (from_source_to_flat_source_to_flat_environment_generation_store v) -/
theorem cv_source_to_flat_recordtype_environment_generation_store_seldef_generation_thm (v : environment_generation_store) :
    cv.Num (environment_generation_store.generation v) =
      cv_source_to_flat_recordtype.environment_generation_store.seldef.generation
        (from_source_to_flat_source_to_flat_environment_generation_store v) := by replayed

/- HOL4: from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment v.envs =
  cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
    (from_source_to_flat_source_to_flat_environment_generation_store v) -/
theorem cv_source_to_flat_recordtype_environment_generation_store_seldef_envs_thm (v : environment_generation_store) :
    from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment (environment_generation_store.envs v) =
      cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
        (from_source_to_flat_source_to_flat_environment_generation_store v) := by replayed

/- HOL4: from_flat_pattern_flat_pattern_config v.pattern_cfg =
  cv_source_to_flat_recordtype.config.seldef.pattern_cfg (from_source_to_flat_source_to_flat_config v) -/
theorem cv_source_to_flat_recordtype_config_seldef_pattern_cfg_thm (v : source_to_flat.config) :
    from_flat_pattern_flat_pattern_config (source_to_flat.config.pattern_cfg v) =
      cv_source_to_flat_recordtype.config.seldef.pattern_cfg (from_source_to_flat_source_to_flat_config v) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_next_indices v.next =
  cv_source_to_flat_recordtype.config.seldef.next (from_source_to_flat_source_to_flat_config v) -/
theorem cv_source_to_flat_recordtype_config_seldef_next_thm (v : source_to_flat.config) :
    from_source_to_flat_source_to_flat_next_indices (source_to_flat.config.next v) =
      cv_source_to_flat_recordtype.config.seldef.next (from_source_to_flat_source_to_flat_config v) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_environment v.mod_env =
  cv_source_to_flat_recordtype.config.seldef.mod_env (from_source_to_flat_source_to_flat_config v) -/
theorem cv_source_to_flat_recordtype_config_seldef_mod_env_thm (v : source_to_flat.config) :
    from_source_to_flat_source_to_flat_environment (source_to_flat.config.mod_env v) =
      cv_source_to_flat_recordtype.config.seldef.mod_env (from_source_to_flat_source_to_flat_config v) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_environment_store v.envs =
  cv_source_to_flat_recordtype.config.seldef.envs (from_source_to_flat_source_to_flat_config v) -/
theorem cv_source_to_flat_recordtype_config_seldef_envs_thm (v : source_to_flat.config) :
    from_source_to_flat_source_to_flat_environment_store (source_to_flat.config.envs v) =
      cv_source_to_flat_recordtype.config.seldef.envs (from_source_to_flat_source_to_flat_config v) := by replayed

/- HOL4: from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) (pat_tups t v) =
  cv_source_to_flat_pat_tups (from_backend_common_backend_common_tra t) (from_list from_mlstring_mlstring_mlstring v) -/
theorem cv_source_to_flat_pat_tups_thm (t : tra) (v : List mlstring) :
    from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) (pat_tups t v) =
      cv_source_to_flat_pat_tups (from_backend_common_backend_common_tra t) (from_list from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_option from_source_to_flat_source_to_flat_environment (open_compile_env path env) =
  cv_source_to_flat_open_compile_env (from_list from_mlstring_mlstring_mlstring path)
    (from_source_to_flat_source_to_flat_environment env) -/
theorem cv_source_to_flat_open_compile_env_thm (path : List mlstring) (env : environment) :
    from_option from_source_to_flat_source_to_flat_environment (open_compile_env path env) =
      cv_source_to_flat_open_compile_env (from_list from_mlstring_mlstring_mlstring path)
        (from_source_to_flat_source_to_flat_environment env) := by replayed

/- HOL4: from_backend_common_backend_common_tra om_tra = cv_source_to_flat_om_tra (cv$Num 0) -/
theorem cv_source_to_flat_om_tra_thm :
    from_backend_common_backend_common_tra om_tra = cv_source_to_flat_om_tra (cv.Num 0) := by replayed

/- HOL4: from_flatLang_flatLang_exp (make_varls n tra idx xs) =
  cv_source_to_flat_make_varls (cv$Num n) (from_backend_common_backend_common_tra tra) (cv$Num idx)
    (from_list from_mlstring_mlstring_mlstring xs) -/
theorem cv_source_to_flat_make_varls_thm (n : Nat) (tra : backend_common.tra) (idx : Nat) (xs : List mlstring) :
    from_flatLang_flatLang_exp (make_varls n tra idx xs) =
      cv_source_to_flat_make_varls (cv.Num n) (from_backend_common_backend_common_tra tra) (cv.Num idx)
        (from_list from_mlstring_mlstring_mlstring xs) := by replayed

/- HOL4: from_pair cv$Num (from_sptree_sptree_spt cv$Num) (lookup_inc i t) =
  cv_source_to_flat_lookup_inc (cv$Num i) (from_sptree_sptree_spt cv$Num t) -/
theorem cv_source_to_flat_lookup_inc_thm (i : Nat) (t : spt Nat) :
    from_pair cv.Num (from_sptree_sptree_spt cv.Num) (lookup_inc i t) =
      cv_source_to_flat_lookup_inc (cv.Num i) (from_sptree_sptree_spt cv.Num t) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_environment (lift_env mn e) =
  cv_source_to_flat_lift_env (from_mlstring_mlstring_mlstring mn) (from_source_to_flat_source_to_flat_environment e) -/
theorem cv_source_to_flat_lift_env_thm (mn : mlstring) (e : environment) :
    from_source_to_flat_source_to_flat_environment (lift_env mn e) =
      cv_source_to_flat_lift_env (from_mlstring_mlstring_mlstring mn) (from_source_to_flat_source_to_flat_environment e) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (join_all_names xs) =
  cv_source_to_flat_join_all_names (from_list from_mlstring_mlstring_mlstring xs) -/
theorem cv_source_to_flat_join_all_names_thm (xs : List mlstring) :
    from_mlstring_mlstring_mlstring (join_all_names xs) =
      cv_source_to_flat_join_all_names (from_list from_mlstring_mlstring_mlstring xs) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (join_all_names_aux v ys) =
  cv_source_to_flat_join_all_names_aux (from_list from_mlstring_mlstring_mlstring v)
    (from_list from_mlstring_mlstring_mlstring ys) -/
theorem cv_source_to_flat_join_all_names_aux_thm (v : List mlstring) (ys : List mlstring) :
    from_list from_mlstring_mlstring_mlstring (join_all_names_aux v ys) =
      cv_source_to_flat_join_all_names_aux (from_list from_mlstring_mlstring_mlstring v)
        (from_list from_mlstring_mlstring_mlstring ys) := by replayed

/- HOL4: b2c (inline_op op) = cv_source_to_flat_inline_op (from_ast_ast_op op) -/
theorem cv_source_to_flat_inline_op_thm (op : ast.op) :
    b2c (inline_op op) = cv_source_to_flat_inline_op (from_ast_ast_op op) := by replayed

/- HOL4: from_flatLang_flatLang_exp (inline_app p n xs) =
  cv_source_to_flat_inline_app (from_ast_ast_op p) (cv$Num n) (from_list from_flatLang_flatLang_exp xs) -/
theorem cv_source_to_flat_inline_app_thm (p : ast.op) (n : Nat) (xs : List flatLang.exp) :
    from_flatLang_flatLang_exp (inline_app p n xs) =
      cv_source_to_flat_inline_app (from_ast_ast_op p) (cv.Num n) (from_list from_flatLang_flatLang_exp xs) := by replayed

/- HOL4: from_flatLang_flatLang_exp (glob_alloc next c) =
  cv_source_to_flat_glob_alloc (from_source_to_flat_source_to_flat_next_indices next)
    (from_source_to_flat_source_to_flat_config c) -/
theorem cv_source_to_flat_glob_alloc_thm (next : next_indices) (c : source_to_flat.config) :
    from_flatLang_flatLang_exp (glob_alloc next c) =
      cv_source_to_flat_glob_alloc (from_source_to_flat_source_to_flat_next_indices next)
        (from_source_to_flat_source_to_flat_config c) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_environment (extend_env e1 e2) =
  cv_source_to_flat_extend_env (from_source_to_flat_source_to_flat_environment e1)
    (from_source_to_flat_source_to_flat_environment e2) -/
theorem cv_source_to_flat_extend_env_thm (e1 : environment) (e2 : environment) :
    from_source_to_flat_source_to_flat_environment (extend_env e1 e2) =
      cv_source_to_flat_extend_env (from_source_to_flat_source_to_flat_environment e1)
        (from_source_to_flat_source_to_flat_environment e2) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_glob_info (exp_info e) = cv_source_to_flat_exp_info (from_ast_ast_exp e) -/
theorem cv_source_to_flat_exp_info_thm (e : ast.exp) :
    from_source_to_flat_source_to_flat_glob_info (exp_info e) = cv_source_to_flat_exp_info (from_ast_ast_exp e) := by replayed

/- HOL4: from_flatLang_flatLang_exp (env_id_tuple gen id) = cv_source_to_flat_env_id_tuple (cv$Num gen) (cv$Num id) -/
theorem cv_source_to_flat_env_id_tuple_thm (gen : Nat) (id : Nat) :
    from_flatLang_flatLang_exp (env_id_tuple gen id) = cv_source_to_flat_env_id_tuple (cv.Num gen) (cv.Num id) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_environment empty_env = cv_source_to_flat_empty_env (cv$Num 0) -/
theorem cv_source_to_flat_empty_env_thm :
    from_source_to_flat_source_to_flat_environment empty_env = cv_source_to_flat_empty_env (cv.Num 0) := by replayed

/- HOL4: from_option (from_pair from_ast_ast_op cv$Num) (dest_prim_call env k v) =
  cv_source_to_flat_dest_prim_call (from_source_to_flat_source_to_flat_environment env) (cv$Num k) (from_ast_ast_exp v) -/
theorem cv_source_to_flat_dest_prim_call_thm (env : environment) (k : Nat) (v : ast.exp) :
    from_option (from_pair from_ast_ast_op cv.Num) (dest_prim_call env k v) =
      cv_source_to_flat_dest_prim_call (from_source_to_flat_source_to_flat_environment env) (cv.Num k)
        (from_ast_ast_exp v) := by replayed

/- HOL4: from_option (from_pair from_ast_ast_op cv$Num) (dest_inline env op es) =
  cv_source_to_flat_dest_inline (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_op op)
    (from_list from_ast_ast_exp es) -/
theorem cv_source_to_flat_dest_inline_thm (env : environment) (op : ast.op) (es : List ast.exp) :
    from_option (from_pair from_ast_ast_op cv.Num) (dest_inline env op es) =
      cv_source_to_flat_dest_inline (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_op op)
        (from_list from_ast_ast_exp es) := by replayed

/- HOL4: from_option (from_pair from_flatLang_flatLang_exp from_flatLang_flatLang_exp) (dest_call v) =
  cv_source_to_flat_dest_call (from_flatLang_flatLang_exp v) -/
theorem cv_source_to_flat_dest_call_thm (v : flatLang.exp) :
    from_option (from_pair from_flatLang_flatLang_exp from_flatLang_flatLang_exp) (dest_call v) =
      cv_source_to_flat_dest_call (from_flatLang_flatLang_exp v) := by replayed

/- HOL4: from_flatLang_flatLang_exp (compile_var t v) =
  cv_source_to_flat_compile_var (from_backend_common_backend_common_tra t)
    (from_source_to_flat_source_to_flat_var_name v) -/
theorem cv_source_to_flat_compile_var_thm (t : tra) (v : var_name) :
    from_flatLang_flatLang_exp (compile_var t v) =
      cv_source_to_flat_compile_var (from_backend_common_backend_common_tra t)
        (from_source_to_flat_source_to_flat_var_name v) := by replayed

/- HOL4: from_pair from_source_to_flat_source_to_flat_config (from_list from_flatLang_flatLang_exp) (compile c p) =
  cv_source_to_flat_compile (from_source_to_flat_source_to_flat_config c) (from_list from_ast_ast_dec p) -/
theorem cv_source_to_flat_compile_thm (c : source_to_flat.config) (p : List dec) :
    from_pair from_source_to_flat_source_to_flat_config (from_list from_flatLang_flatLang_exp)
        (source_to_flat.compile c p) =
      cv_source_to_flat_compile (from_source_to_flat_source_to_flat_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair from_source_to_flat_source_to_flat_config (from_list from_flatLang_flatLang_exp) (compile_prog c p) =
  cv_source_to_flat_compile_prog (from_source_to_flat_source_to_flat_config c) (from_list from_ast_ast_dec p) -/
theorem cv_source_to_flat_compile_prog_thm (c : source_to_flat.config) (p : List dec) :
    from_pair from_source_to_flat_source_to_flat_config (from_list from_flatLang_flatLang_exp)
        (source_to_flat.compile_prog c p) =
      cv_source_to_flat_compile_prog (from_source_to_flat_source_to_flat_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_flatLang_flatLang_pat (compile_pat env v) =
  cv_source_to_flat_compile_pat (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_pat v) -/
theorem cv_source_to_flat_compile_pat_thm (env : environment) (v : ast.pat) :
    from_flatLang_flatLang_pat (compile_pat env v) =
      cv_source_to_flat_compile_pat (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_pat v) := by replayed

/- HOL4: from_list from_flatLang_flatLang_exp (compile_flat pcfg p) =
  cv_source_to_flat_compile_flat (from_flat_pattern_flat_pattern_config pcfg) (from_list from_flatLang_flatLang_exp p) -/
theorem cv_source_to_flat_compile_flat_thm (pcfg : flat_pattern.config) (p : List flatLang.exp) :
    from_list from_flatLang_flatLang_exp (compile_flat pcfg p) =
      cv_source_to_flat_compile_flat (from_flat_pattern_flat_pattern_config pcfg) (from_list from_flatLang_flatLang_exp p) := by replayed

/- HOL4: (source_to_flat_compile_exp_pre t env v ⇒
   from_flatLang_flatLang_exp (compile_exp t env v) =
   cv_source_to_flat_compile_exp (from_list from_mlstring_mlstring_mlstring t)
     (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_exp v)) ∧
  (source_to_flat_compile_exps_pre t env v ⇒
   from_list from_flatLang_flatLang_exp (compile_exps t env v) =
   cv_source_to_flat_compile_exps (from_list from_mlstring_mlstring_mlstring t)
     (from_source_to_flat_source_to_flat_environment env) (from_list from_ast_ast_exp v)) ∧
  (source_to_flat_compile_pes_pre t env v ⇒
   from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) (compile_pes t env v) =
   cv_source_to_flat_compile_pes (from_list from_mlstring_mlstring_mlstring t)
     (from_source_to_flat_source_to_flat_environment env) (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v)) ∧
  (source_to_flat_compile_funs_pre t env v ⇒
   from_list
     (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
     (compile_funs t env v) =
   cv_source_to_flat_compile_funs (from_list from_mlstring_mlstring_mlstring t)
     (from_source_to_flat_source_to_flat_environment env)
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
        v)) -/
theorem cv_source_to_flat_compile_exp_thm (t : List mlstring) (env : environment) (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      (source_to_flat_compile_exp_pre t env v →
          from_flatLang_flatLang_exp (source_to_flat.compile_exp t env v) =
            cv_source_to_flat_compile_exp (from_list from_mlstring_mlstring_mlstring t)
              (from_source_to_flat_source_to_flat_environment env) (from_ast_ast_exp v)) ∧
        (source_to_flat_compile_exps_pre t env v_1 →
            from_list from_flatLang_flatLang_exp (compile_exps t env v_1) =
              cv_source_to_flat_compile_exps (from_list from_mlstring_mlstring_mlstring t)
                (from_source_to_flat_source_to_flat_environment env) (from_list from_ast_ast_exp v_1)) ∧
          (source_to_flat_compile_pes_pre t env v_2 →
              from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) (compile_pes t env v_2) =
                cv_source_to_flat_compile_pes (from_list from_mlstring_mlstring_mlstring t)
                  (from_source_to_flat_source_to_flat_environment env)
                  (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2)) ∧
            (source_to_flat_compile_funs_pre t env v_3 →
              from_list
                  (from_pair from_mlstring_mlstring_mlstring
                    (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                  (compile_funs t env v_3) =
                cv_source_to_flat_compile_funs (from_list from_mlstring_mlstring_mlstring t)
                  (from_source_to_flat_source_to_flat_environment env)
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                    v_3)) := by replayed

/- HOL4: from_pair cv$Num
    (from_pair from_source_to_flat_source_to_flat_next_indices
       (from_pair from_source_to_flat_source_to_flat_environment
          (from_pair from_source_to_flat_source_to_flat_environment_generation_store
             (from_list from_flatLang_flatLang_exp)))) (compile_decs t n next env envs xs) =
  cv_source_to_flat_compile_decs (from_list from_mlstring_mlstring_mlstring t) (cv$Num n)
    (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
    (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_list from_ast_ast_dec xs) -/
theorem cv_source_to_flat_compile_decs_thm (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store) (xs : List dec) :
    from_pair cv.Num
        (from_pair from_source_to_flat_source_to_flat_next_indices
          (from_pair from_source_to_flat_source_to_flat_environment
            (from_pair from_source_to_flat_source_to_flat_environment_generation_store
              (from_list from_flatLang_flatLang_exp))))
        (source_to_flat.compile_decs t n next env envs xs) =
      cv_source_to_flat_compile_decs (from_list from_mlstring_mlstring_mlstring t) (cv.Num n)
        (from_source_to_flat_source_to_flat_next_indices next) (from_source_to_flat_source_to_flat_environment env)
        (from_source_to_flat_source_to_flat_environment_generation_store envs) (from_list from_ast_ast_dec xs) := by replayed

/- HOL4: from_flatLang_flatLang_op (astOp_to_flatOp op) = cv_source_to_flat_astOp_to_flatOp (from_ast_ast_op op) -/
theorem cv_source_to_flat_astOp_to_flatOp_thm (op : ast.op) :
    from_flatLang_flatLang_op (astOp_to_flatOp op) = cv_source_to_flat_astOp_to_flatOp (from_ast_ast_op op) := by replayed

/- HOL4: from_pair
    (from_namespace_namespace_namespace f_a f_b
       (from_pair cv$Num (from_option (from_pair f_c (from_list (from_pair cv$Num cv$Num))))))
    (from_sptree_sptree_spt cv$Num) (alloc_tags tid ctors) =
  cv_source_to_flat_alloc_tags (f_c tid) (from_list (from_pair f_b (from_list f_d)) ctors) -/
theorem cv_source_to_flat_alloc_tags_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (tid : γ) (ctors : List (β × List δ)) (f_d : δ → cv) :
    from_pair
        (from_namespace_namespace_namespace f_a f_b
          (from_pair cv.Num (from_option (from_pair f_c (from_list (from_pair cv.Num cv.Num))))))
        (from_sptree_sptree_spt cv.Num) (alloc_tags tid ctors) =
      cv_source_to_flat_alloc_tags (f_c tid) (from_list (from_pair f_b (from_list f_d)) ctors) := by replayed

/- HOL4: from_pair (from_namespace_namespace_namespace f_a f_b cv$Num)
    (from_pair (from_sptree_sptree_spt cv$Num) (from_list (from_pair cv$Num cv$Num))) (alloc_tags1 v) =
  cv_source_to_flat_alloc_tags1 (from_list (from_pair f_b (from_list f_c)) v) -/
theorem cv_source_to_flat_alloc_tags1_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (v : List (β × List γ)) (f_c : γ → cv) :
    from_pair (from_namespace_namespace_namespace f_a f_b cv.Num)
        (from_pair (from_sptree_sptree_spt cv.Num) (from_list (from_pair cv.Num cv.Num))) (alloc_tags1 v) =
      cv_source_to_flat_alloc_tags1 (from_list (from_pair f_b (from_list f_c)) v) := by replayed

/- HOL4: from_flatLang_flatLang_exp alloc_env_ref = cv_source_to_flat_alloc_env_ref (cv$Num 0) -/
theorem cv_source_to_flat_alloc_env_ref_thm :
    from_flatLang_flatLang_exp alloc_env_ref = cv_source_to_flat_alloc_env_ref (cv.Num 0) := by replayed

/- HOL4: from_list (from_pair f_a from_source_to_flat_source_to_flat_var_name) (alloc_defs n next v) =
  cv_source_to_flat_alloc_defs (cv$Num n) (cv$Num next) (from_list f_a v) -/
theorem cv_source_to_flat_alloc_defs_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Nat) (next : Nat) (v : List α) :
    from_list (from_pair f_a from_source_to_flat_source_to_flat_var_name) (alloc_defs n next v) =
      cv_source_to_flat_alloc_defs (cv.Num n) (cv.Num next) (from_list f_a v) := by replayed

/- HOL4: b2c (tree_value v) = cv_source_lift_consts_tree_value (from_source_lift_consts_source_lift_consts_lift_tree v) -/
theorem cv_source_lift_consts_tree_value_thm (v : lift_tree) :
    b2c (tree_value v) = cv_source_lift_consts_tree_value (from_source_lift_consts_source_lift_consts_lift_tree v) := by replayed

/- HOL4: from_mlstring_fmap from_unit (tree_fvs v) =
  cv_source_lift_consts_tree_fvs (from_source_lift_consts_source_lift_consts_lift_tree v) -/
theorem cv_source_lift_consts_tree_fvs_thm (v : lift_tree) :
    from_mlstring_fmap from_unit (tree_fvs v) =
      cv_source_lift_consts_tree_fvs (from_source_lift_consts_source_lift_consts_lift_tree v) := by replayed

/- HOL4: from_ast_ast_exp (tree_exp v) =
  cv_source_lift_consts_tree_exp (from_source_lift_consts_source_lift_consts_lift_tree v) -/
theorem cv_source_lift_consts_tree_exp_thm (v : lift_tree) :
    from_ast_ast_exp (tree_exp v) =
      cv_source_lift_consts_tree_exp (from_source_lift_consts_source_lift_consts_lift_tree v) := by replayed

/- HOL4: from_mlstring_fmap from_unit str_empty = cv_source_lift_consts_str_empty (cv$Num 0) -/
theorem cv_source_lift_consts_str_empty_thm :
    from_mlstring_fmap from_unit str_empty = cv_source_lift_consts_str_empty (cv.Num 0) := by replayed

/- HOL4: from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring (rename_var ren v) =
  cv_source_lift_consts_rename_var (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
    (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) -/
theorem cv_source_lift_consts_rename_var_thm (ren : fmap mlstring mlstring) (v : «namespace».id mlstring mlstring) :
    from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring (rename_var ren v) =
      cv_source_lift_consts_rename_var (from_mlstring_fmap from_mlstring_mlstring_mlstring ren)
        (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: b2c (maps_disjoint fvs bound) =
  cv_source_lift_consts_maps_disjoint (from_mlstring_fmap from_unit fvs) (from_mlstring_fmap f_a bound) -/
theorem cv_source_lift_consts_maps_disjoint_thm {α : Type} [Nonempty α] (fvs : fmap mlstring Unit) (bound : fmap mlstring α) (f_a : α → cv) :
    b2c (maps_disjoint fvs bound) =
      cv_source_lift_consts_maps_disjoint (from_mlstring_fmap from_unit fvs) (from_mlstring_fmap f_a bound) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (make_name n) = cv_source_lift_consts_make_name (cv$Num n) -/
theorem cv_source_lift_consts_make_name_thm (n : Nat) :
    from_mlstring_mlstring_mlstring (make_name n) = cv_source_lift_consts_make_name (cv.Num n) := by replayed

/- HOL4: from_ast_ast_dec (make_local ds d) =
  cv_source_lift_consts_make_local (from_list from_ast_ast_dec ds) (from_ast_ast_dec d) -/
theorem cv_source_lift_consts_make_local_thm (ds : List dec) (d : dec) :
    from_ast_ast_dec (make_local ds d) =
      cv_source_lift_consts_make_local (from_list from_ast_ast_dec ds) (from_ast_ast_dec d) := by replayed

/- HOL4: b2c (is_word64_lit v) = cv_source_lift_consts_is_word64_lit (from_ast_ast_exp v) -/
theorem cv_source_lift_consts_is_word64_lit_thm (v : ast.exp) :
    b2c (is_word64_lit v) = cv_source_lift_consts_is_word64_lit (from_ast_ast_exp v) := by replayed

/- HOL4: b2c (is_trivial e) = cv_source_lift_consts_is_trivial (from_ast_ast_exp e) -/
theorem cv_source_lift_consts_is_trivial_thm (e : ast.exp) :
    b2c (is_trivial e) = cv_source_lift_consts_is_trivial (from_ast_ast_exp e) := by replayed

/- HOL4: b2c (is_shift_name v) =
  cv_source_lift_consts_is_shift_name
    (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) -/
theorem cv_source_lift_consts_is_shift_name_thm (v : «namespace».id mlstring mlstring) :
    b2c (is_shift_name v) =
      cv_source_lift_consts_is_shift_name
        (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: b2c (is_shift_call v) = cv_source_lift_consts_is_shift_call (from_ast_ast_exp v) -/
theorem cv_source_lift_consts_is_shift_call_thm (v : ast.exp) :
    b2c (is_shift_call v) = cv_source_lift_consts_is_shift_call (from_ast_ast_exp v) := by replayed

/- HOL4: b2c (is_lit_shift op es) = cv_source_lift_consts_is_lit_shift (from_ast_ast_op op) (from_list from_ast_ast_exp es) -/
theorem cv_source_lift_consts_is_lit_shift_thm (op : ast.op) (es : List ast.exp) :
    b2c (is_lit_shift op es) = cv_source_lift_consts_is_lit_shift (from_ast_ast_op op) (from_list from_ast_ast_exp es) := by replayed

/- HOL4: b2c (is_Fun v) = cv_source_lift_consts_is_Fun (from_ast_ast_exp v) -/
theorem cv_source_lift_consts_is_Fun_thm (v : ast.exp) :
    b2c (is_Fun v) = cv_source_lift_consts_is_Fun (from_ast_ast_exp v) := by replayed

/- HOL4: from_pair from_ast_ast_exp (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
    (emit_value e v) =
  cv_source_lift_consts_emit_value (from_ast_ast_exp e)
    (from_pair cv$Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) v) -/
theorem cv_source_lift_consts_emit_value_thm (e : ast.exp) (v : Nat × List dec × fmap mlstring Unit) :
    from_pair from_ast_ast_exp (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)))
        (emit_value e v) =
      cv_source_lift_consts_emit_value (from_ast_ast_exp e)
        (from_pair cv.Num (from_pair (from_list from_ast_ast_dec) (from_mlstring_fmap from_unit)) v) := by replayed

/- HOL4: from_pair f_a (from_pair (from_list f_b) f_c) (emit_dec d v) =
  cv_source_lift_consts_emit_dec (f_b d) (from_pair f_a (from_pair (from_list f_b) f_c) v) -/
theorem cv_source_lift_consts_emit_dec_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (d : β) (v : α × List β × γ) :
    from_pair f_a (from_pair (from_list f_b) f_c) (emit_dec d v) =
      cv_source_lift_consts_emit_dec (f_b d) (from_pair f_a (from_pair (from_list f_b) f_c) v) := by replayed

/- HOL4: from_mlstring_fmap f_a (delete_all v s) =
  cv_source_lift_consts_delete_all (from_list from_mlstring_mlstring_mlstring v) (from_mlstring_fmap f_a s) -/
theorem cv_source_lift_consts_delete_all_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List mlstring) (s : fmap mlstring α) :
    from_mlstring_fmap f_a (delete_all v s) =
      cv_source_lift_consts_delete_all (from_list from_mlstring_mlstring_mlstring v) (from_mlstring_fmap f_a s) := by replayed

/- HOL4: (source_lift_consts_compile_dec_pre v ⇒
   from_ast_ast_dec (compile_dec v) = cv_source_lift_consts_compile_dec (from_ast_ast_dec v)) ∧
  (source_lift_consts_compile_decs_pre v ⇒
   from_list from_ast_ast_dec (compile_decs v) = cv_source_lift_consts_compile_decs (from_list from_ast_ast_dec v)) -/
theorem cv_source_lift_consts_compile_dec_thm (v : dec) :
    ∀ (v_1 : List dec),
      (source_lift_consts_compile_dec_pre v →
          from_ast_ast_dec (source_lift_consts.compile_dec v) = cv_source_lift_consts_compile_dec (from_ast_ast_dec v)) ∧
        (source_lift_consts_compile_decs_pre v_1 →
          from_list from_ast_ast_dec (source_lift_consts.compile_decs v_1) =
            cv_source_lift_consts_compile_decs (from_list from_ast_ast_dec v_1)) := by replayed

/- HOL4: from_pair (from_list from_mlstring_mlstring_mlstring)
    (from_pair cv$Num (from_pair f_a (from_mlstring_fmap from_unit))) (choose_names bound v st) =
  cv_source_lift_consts_choose_names (from_mlstring_fmap from_unit bound) (from_list from_mlstring_mlstring_mlstring v)
    (from_pair cv$Num (from_pair f_a (from_mlstring_fmap from_unit)) st) -/
theorem cv_source_lift_consts_choose_names_thm {α : Type} [Nonempty α] (f_a : α → cv) (bound : fmap mlstring Unit) (v : List mlstring) (st : Nat × α × fmap mlstring Unit) :
    from_pair (from_list from_mlstring_mlstring_mlstring)
        (from_pair cv.Num (from_pair f_a (from_mlstring_fmap from_unit))) (choose_names bound v st) =
      cv_source_lift_consts_choose_names (from_mlstring_fmap from_unit bound)
        (from_list from_mlstring_mlstring_mlstring v) (from_pair cv.Num (from_pair f_a (from_mlstring_fmap from_unit)) st) := by replayed

/- HOL4: from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num (from_pair f_a (from_mlstring_fmap from_unit)))
    (choose_name bound x v) =
  cv_source_lift_consts_choose_name (from_mlstring_fmap from_unit bound) (from_mlstring_mlstring_mlstring x)
    (from_pair cv$Num (from_pair f_a (from_mlstring_fmap from_unit)) v) -/
theorem cv_source_lift_consts_choose_name_thm {α : Type} [Nonempty α] (f_a : α → cv) (bound : fmap mlstring Unit) (x : mlstring) (v : Nat × α × fmap mlstring Unit) :
    from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num (from_pair f_a (from_mlstring_fmap from_unit)))
        (choose_name bound x v) =
      cv_source_lift_consts_choose_name (from_mlstring_fmap from_unit bound) (from_mlstring_mlstring_mlstring x)
        (from_pair cv.Num (from_pair f_a (from_mlstring_fmap from_unit)) v) := by replayed

/- HOL4: cv$Num (bump x n) = cv_source_lift_consts_bump (from_mlstring_mlstring_mlstring x) (cv$Num n) -/
theorem cv_source_lift_consts_bump_thm (x : mlstring) (n : Nat) :
    cv.Num (bump x n) = cv_source_lift_consts_bump (from_mlstring_mlstring_mlstring x) (cv.Num n) := by replayed

/- HOL4: cv$Num (bump_pat n v) = cv_source_lift_consts_bump_pat (cv$Num n) (from_ast_ast_pat v) ∧
  cv$Num (bump_pats n v) = cv_source_lift_consts_bump_pats (cv$Num n) (from_list from_ast_ast_pat v) -/
theorem cv_source_lift_consts_bump_pat_thm (n : Nat) (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      cv.Num (bump_pat n v) = cv_source_lift_consts_bump_pat (cv.Num n) (from_ast_ast_pat v) ∧
        cv.Num (bump_pats n v_1) = cv_source_lift_consts_bump_pats (cv.Num n) (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: cv$Num (bump_all v n) = cv_source_lift_consts_bump_all (from_list from_mlstring_mlstring_mlstring v) (cv$Num n) -/
theorem cv_source_lift_consts_bump_all_thm (v : List mlstring) (n : Nat) :
    cv.Num (bump_all v n) = cv_source_lift_consts_bump_all (from_list from_mlstring_mlstring_mlstring v) (cv.Num n) := by replayed

/- HOL4: from_mlstring_fmap from_unit (bind_all v bound) =
  cv_source_lift_consts_bind_all (from_list from_mlstring_mlstring_mlstring v) (from_mlstring_fmap from_unit bound) -/
theorem cv_source_lift_consts_bind_all_thm (v : List mlstring) (bound : fmap mlstring Unit) :
    from_mlstring_fmap from_unit (bind_all v bound) =
      cv_source_lift_consts_bind_all (from_list from_mlstring_mlstring_mlstring v) (from_mlstring_fmap from_unit bound) := by replayed

/- HOL4: (source_lift_consts_annotate_exp_pre t v ⇒
   from_pair from_source_lift_consts_source_lift_consts_lift_tree (from_pair cv$Num (from_mlstring_fmap from_unit))
     (annotate_exp t v) =
   cv_source_lift_consts_annotate_exp (from_list from_mlstring_mlstring_mlstring t) (from_ast_ast_exp v)) ∧
  (source_lift_consts_annotate_exps_pre t v ⇒
   from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
     (from_pair cv$Num (from_mlstring_fmap from_unit)) (annotate_exps t v) =
   cv_source_lift_consts_annotate_exps (from_list from_mlstring_mlstring_mlstring t) (from_list from_ast_ast_exp v)) ∧
  (source_lift_consts_annotate_pes_pre t v ⇒
   from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
     (from_pair cv$Num (from_mlstring_fmap from_unit)) (annotate_pes t v) =
   cv_source_lift_consts_annotate_pes (from_list from_mlstring_mlstring_mlstring t)
     (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v)) ∧
  (source_lift_consts_annotate_funs_pre t v ⇒
   from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
     (from_pair cv$Num (from_mlstring_fmap from_unit)) (annotate_funs t v) =
   cv_source_lift_consts_annotate_funs (from_list from_mlstring_mlstring_mlstring t)
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
        v)) -/
theorem cv_source_lift_consts_annotate_exp_thm (t : List mlstring) (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      (source_lift_consts_annotate_exp_pre t v →
          from_pair from_source_lift_consts_source_lift_consts_lift_tree (from_pair cv.Num (from_mlstring_fmap from_unit))
              (annotate_exp t v) =
            cv_source_lift_consts_annotate_exp (from_list from_mlstring_mlstring_mlstring t) (from_ast_ast_exp v)) ∧
        (source_lift_consts_annotate_exps_pre t v_1 →
            from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
                (from_pair cv.Num (from_mlstring_fmap from_unit)) (annotate_exps t v_1) =
              cv_source_lift_consts_annotate_exps (from_list from_mlstring_mlstring_mlstring t)
                (from_list from_ast_ast_exp v_1)) ∧
          (source_lift_consts_annotate_pes_pre t v_2 →
              from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
                  (from_pair cv.Num (from_mlstring_fmap from_unit)) (annotate_pes t v_2) =
                cv_source_lift_consts_annotate_pes (from_list from_mlstring_mlstring_mlstring t)
                  (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2)) ∧
            (source_lift_consts_annotate_funs_pre t v_3 →
              from_pair (from_list from_source_lift_consts_source_lift_consts_lift_tree)
                  (from_pair cv.Num (from_mlstring_fmap from_unit)) (annotate_funs t v_3) =
                cv_source_lift_consts_annotate_funs (from_list from_mlstring_mlstring_mlstring t)
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                    v_3)) := by replayed

/- HOL4: b2c (allow_lift op es) = cv_source_lift_consts_allow_lift (from_ast_ast_op op) (from_list from_ast_ast_exp es) -/
theorem cv_source_lift_consts_allow_lift_thm (op : ast.op) (es : List ast.exp) :
    b2c (allow_lift op es) = cv_source_lift_consts_allow_lift (from_ast_ast_op op) (from_list from_ast_ast_exp es) := by replayed

/- HOL4: from_option (from_pair (from_list from_ast_ast_dec) from_ast_ast_dec) (lift_lets sofar d) =
  cv_source_let_lift_lets (from_list from_ast_ast_dec sofar) (from_ast_ast_dec d) -/
theorem cv_source_let_lift_lets_thm (sofar : List dec) (d : dec) :
    from_option (from_pair (from_list from_ast_ast_dec) from_ast_ast_dec) (lift_lets sofar d) =
      cv_source_let_lift_lets (from_list from_ast_ast_dec sofar) (from_ast_ast_dec d) := by replayed

/- HOL4: from_option (from_pair from_ast_ast_dec from_ast_ast_dec) (lift_let v) = cv_source_let_lift_let (from_ast_ast_dec v) -/
theorem cv_source_let_lift_let_thm (v : dec) :
    from_option (from_pair from_ast_ast_dec from_ast_ast_dec) (lift_let v) = cv_source_let_lift_let (from_ast_ast_dec v) := by replayed

/- HOL4: from_option
    (from_pair
       (from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)))
       from_ast_ast_exp) (dest_Letrec v) = cv_source_let_dest_Letrec (from_ast_ast_exp v) -/
theorem cv_source_let_dest_Letrec_thm (v : ast.exp) :
    from_option
        (from_pair
          (from_list
            (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp)))
          from_ast_ast_exp)
        (dest_Letrec v) =
      cv_source_let_dest_Letrec (from_ast_ast_exp v) := by replayed

/- HOL4: from_option (from_pair (from_option from_mlstring_mlstring_mlstring) (from_pair from_ast_ast_exp from_ast_ast_exp))
    (dest_Let v) = cv_source_let_dest_Let (from_ast_ast_exp v) -/
theorem cv_source_let_dest_Let_thm (v : ast.exp) :
    from_option (from_pair (from_option from_mlstring_mlstring_mlstring) (from_pair from_ast_ast_exp from_ast_ast_exp))
        (dest_Let v) =
      cv_source_let_dest_Let (from_ast_ast_exp v) := by replayed

/- HOL4: source_let_compile_decs_pre v ⇒
  from_list from_ast_ast_dec (compile_decs v) = cv_source_let_compile_decs (from_list from_ast_ast_dec v) -/
theorem cv_source_let_compile_decs_thm (v : List dec) :
    source_let_compile_decs_pre v →
      from_list from_ast_ast_dec (source_let.compile_decs v) = cv_source_let_compile_decs (from_list from_ast_ast_dec v) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (rename n) = cv_source_eval_init_rename (from_mlstring_mlstring_mlstring n) -/
theorem cv_source_eval_init_rename_thm (n : mlstring) :
    from_mlstring_mlstring_mlstring (rename n) = cv_source_eval_init_rename (from_mlstring_mlstring_mlstring n) := by replayed

/- HOL4: from_namespace_namespace_id f_a from_mlstring_mlstring_mlstring (rename_id v) =
  cv_source_eval_init_rename_id (from_namespace_namespace_id f_a from_mlstring_mlstring_mlstring v) -/
theorem cv_source_eval_init_rename_id_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : «namespace».id α mlstring) :
    from_namespace_namespace_id f_a from_mlstring_mlstring_mlstring (rename_id v) =
      cv_source_eval_init_rename_id (from_namespace_namespace_id f_a from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_ast_ast_dec prelude = cv_source_eval_init_prelude (cv$Num 0) -/
theorem cv_source_eval_init_prelude_thm : from_ast_ast_dec prelude = cv_source_eval_init_prelude (cv.Num 0) := by replayed

/- HOL4: from_ast_ast_exp init_body = cv_source_eval_init_init_body (cv$Num 0) -/
theorem cv_source_eval_init_init_body_thm :
    from_ast_ast_exp init_body = cv_source_eval_init_init_body (cv.Num 0) := by replayed

/- HOL4: from_ast_ast_exp eval_fail = cv_source_eval_init_eval_fail (cv$Num 0) -/
theorem cv_source_eval_init_eval_fail_thm :
    from_ast_ast_exp eval_fail = cv_source_eval_init_eval_fail (cv.Num 0) := by replayed

/- HOL4: from_ast_ast_exp eval_body = cv_source_eval_init_eval_body (cv$Num 0) -/
theorem cv_source_eval_init_eval_body_thm :
    from_ast_ast_exp eval_body = cv_source_eval_init_eval_body (cv.Num 0) := by replayed

/- HOL4: from_list from_ast_ast_dec (compile_decs p) = cv_source_eval_init_compile_decs (from_list from_ast_ast_dec p) -/
theorem cv_source_eval_init_compile_decs_thm (p : List dec) :
    from_list from_ast_ast_dec (source_eval_init.compile_decs p) =
      cv_source_eval_init_compile_decs (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (update_names used d) =
  cv_source_dce_update_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
    (from_ast_ast_dec d) -/
theorem cv_source_dce_update_names_thm (used : fmap mlstring Unit × long_names) (d : dec) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (update_names used d) =
      cv_source_dce_update_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
        (from_ast_ast_dec d) := by replayed

/- HOL4:  [.]
from_list (from_pair f_a f_b) (upd_alist v mn s) =
  cv_source_dce_upd_alist (from_list (from_pair f_a f_b) v) (f_a mn) (f_b s) -/
theorem cv_source_dce_upd_alist_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (t_a : cv → α) (f_b : β → cv) (v : List (α × β)) (mn : α) (s : β) :
    from_to f_a t_a →
      from_list (from_pair f_a f_b) (upd_alist v mn s) =
        cv_source_dce_upd_alist (from_list (from_pair f_a f_b) v) (f_a mn) (f_b s) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (union_names v0 v) =
  cv_source_dce_union_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v0)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v) ∧
  from_source_dce_source_dce_long_names (union_longs v l) =
  cv_source_dce_union_longs (from_source_dce_source_dce_long_names v) (from_source_dce_source_dce_long_names l) -/
theorem cv_source_dce_union_names_thm (v0 : fmap mlstring Unit × long_names) (v : fmap mlstring Unit × long_names) :
    ∀ (v_1 l : long_names),
      from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (union_names v0 v) =
          cv_source_dce_union_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v0)
            (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v) ∧
        from_source_dce_source_dce_long_names (union_longs v_1 l) =
          cv_source_dce_union_longs (from_source_dce_source_dce_long_names v_1) (from_source_dce_source_dce_long_names l) := by replayed

/- HOL4: b2c (total_pat v) = cv_source_dce_total_pat (from_ast_ast_pat v) ∧
  b2c (total_pat_list v) = cv_source_dce_total_pat_list (from_list from_ast_ast_pat v) -/
theorem cv_source_dce_total_pat_thm (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      b2c (total_pat v) = cv_source_dce_total_pat (from_ast_ast_pat v) ∧
        b2c (total_pat_list v_1) = cv_source_dce_total_pat_list (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (strip_mod mn v) =
  cv_source_dce_strip_mod (from_mlstring_mlstring_mlstring mn)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v) -/
theorem cv_source_dce_strip_mod_thm (mn : mlstring) (v : fmap mlstring Unit × long_names) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (strip_mod mn v) =
      cv_source_dce_strip_mod (from_mlstring_mlstring_mlstring mn)
        (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v) := by replayed

/- HOL4: b2c (pure_op op) = cv_source_dce_pure_op (from_ast_ast_op op) -/
theorem cv_source_dce_pure_op_thm (op : ast.op) :
    b2c (source_dce.pure_op op) = cv_source_dce_pure_op (from_ast_ast_op op) := by replayed

/- HOL4: b2c (pure_exp v) = cv_source_dce_pure_exp (from_ast_ast_exp v) ∧
  b2c (pure_exp_list v) = cv_source_dce_pure_exp_list (from_list from_ast_ast_exp v) ∧
  b2c (pure_exp_pes v) = cv_source_dce_pure_exp_pes (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v) -/
theorem cv_source_dce_pure_exp_thm (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)),
      b2c (source_dce.pure_exp v) = cv_source_dce_pure_exp (from_ast_ast_exp v) ∧
        b2c (pure_exp_list v_1) = cv_source_dce_pure_exp_list (from_list from_ast_ast_exp v_1) ∧
          b2c (pure_exp_pes v_2) =
            cv_source_dce_pure_exp_pes (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2) := by replayed

/- HOL4: from_ast_ast_pat (prune_pat used v) =
  cv_source_dce_prune_pat (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
    (from_ast_ast_pat v) ∧
  from_list from_ast_ast_pat (prune_pat_list used v) =
  cv_source_dce_prune_pat_list (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
    (from_list from_ast_ast_pat v) -/
theorem cv_source_dce_prune_pat_thm (used : fmap mlstring Unit × long_names) (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      from_ast_ast_pat (prune_pat used v) =
          cv_source_dce_prune_pat (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
            (from_ast_ast_pat v) ∧
        from_list from_ast_ast_pat (prune_pat_list used v_1) =
          cv_source_dce_prune_pat_list
            (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
            (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: from_ast_ast_dec (prune_dec used v) =
  cv_source_dce_prune_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
    (from_ast_ast_dec v) -/
theorem cv_source_dce_prune_dec_thm (used : fmap mlstring Unit × long_names) (v : dec) :
    from_ast_ast_dec (prune_dec used v) =
      cv_source_dce_prune_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
        (from_ast_ast_dec v) := by replayed

/- HOL4: b2c (open_free_dec v) = cv_source_dce_open_free_dec (from_ast_ast_dec v) ∧
  b2c (open_free_decs v) = cv_source_dce_open_free_decs (from_list from_ast_ast_dec v) -/
theorem cv_source_dce_open_free_dec_thm (v : dec) :
    ∀ (v_1 : List dec),
      b2c (open_free_dec v) = cv_source_dce_open_free_dec (from_ast_ast_dec v) ∧
        b2c (open_free_decs v_1) = cv_source_dce_open_free_decs (from_list from_ast_ast_dec v_1) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (lookup_mod v mn) =
  cv_source_dce_lookup_mod (from_source_dce_source_dce_long_names v) (from_mlstring_mlstring_mlstring mn) -/
theorem cv_source_dce_lookup_mod_thm (v : long_names) (mn : mlstring) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (lookup_mod v mn) =
      cv_source_dce_lookup_mod (from_source_dce_source_dce_long_names v) (from_mlstring_mlstring_mlstring mn) := by replayed

/- HOL4: b2c (is_used v n) =
  cv_source_dce_is_used (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v)
    (from_mlstring_mlstring_mlstring n) -/
theorem cv_source_dce_is_used_thm (v : fmap mlstring Unit × long_names) (n : mlstring) :
    b2c (is_used v n) =
      cv_source_dce_is_used (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v)
        (from_mlstring_mlstring_mlstring n) := by replayed

/- HOL4: from_source_dce_source_dce_long_names (insert_mod v mn s) =
  cv_source_dce_insert_mod (from_source_dce_source_dce_long_names v) (from_mlstring_mlstring_mlstring mn)
    (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names s) -/
theorem cv_source_dce_insert_mod_thm (v : long_names) (mn : mlstring) (s : fmap mlstring Unit × long_names) :
    from_source_dce_source_dce_long_names (insert_mod v mn s) =
      cv_source_dce_insert_mod (from_source_dce_source_dce_long_names v) (from_mlstring_mlstring_mlstring mn)
        (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names s) := by replayed

/- HOL4: b2c (has_Denv_dec v) = cv_source_dce_has_Denv_dec (from_ast_ast_dec v) ∧
  b2c (has_Denv_decs v) = cv_source_dce_has_Denv_decs (from_list from_ast_ast_dec v) -/
theorem cv_source_dce_has_Denv_dec_thm (v : dec) :
    ∀ (v_1 : List dec),
      b2c (has_Denv_dec v) = cv_source_dce_has_Denv_dec (from_ast_ast_dec v) ∧
        b2c (has_Denv_decs v_1) = cv_source_dce_has_Denv_decs (from_list from_ast_ast_dec v_1) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_dec acc v) =
  cv_source_dce_free_vars_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
    (from_ast_ast_dec v) -/
theorem cv_source_dce_free_vars_dec_thm (acc : fmap mlstring Unit × long_names) (v : dec) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (free_vars_dec acc v) =
      cv_source_dce_free_vars_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names acc)
        (from_ast_ast_dec v) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names empty_names =
  cv_source_dce_empty_names (cv$Num 0) -/
theorem cv_source_dce_empty_names_thm :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names empty_names =
      cv_source_dce_empty_names (cv.Num 0) := by replayed

/- HOL4: from_option from_int (dest_int_lit v) = cv_source_dce_dest_int_lit (from_ast_ast_exp v) -/
theorem cv_source_dce_dest_int_lit_thm (v : ast.exp) :
    from_option from_int (dest_int_lit v) = cv_source_dce_dest_int_lit (from_ast_ast_exp v) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (delete_names s v) =
  cv_source_dce_delete_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names s)
    (from_list from_mlstring_mlstring_mlstring v) -/
theorem cv_source_dce_delete_names_thm (s : fmap mlstring Unit × long_names) (v : List mlstring) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (delete_names s v) =
      cv_source_dce_delete_names (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names s)
        (from_list from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (delete_name v n) =
  cv_source_dce_delete_name (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v)
    (from_mlstring_mlstring_mlstring n) -/
theorem cv_source_dce_delete_name_thm (v : fmap mlstring Unit × long_names) (n : mlstring) :
    from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (delete_name v n) =
      cv_source_dce_delete_name (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v)
        (from_mlstring_mlstring_mlstring n) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (dec_binds v) = cv_source_dce_dec_binds (from_ast_ast_dec v) -/
theorem cv_source_dce_dec_binds_thm (v : dec) :
    from_list from_mlstring_mlstring_mlstring (dec_binds v) = cv_source_dce_dec_binds (from_ast_ast_dec v) := by replayed

/- HOL4: (source_dce_dce_decs_pre used v ⇒
   from_pair (from_misc_misc_app_list from_ast_ast_dec)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names) (dce_decs used v) =
   cv_source_dce_dce_decs (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
     (from_list from_ast_ast_dec v)) ∧
  (source_dce_dce_dec_pre used v ⇒
   from_pair (from_misc_misc_app_list from_ast_ast_dec)
     (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names) (dce_dec used v) =
   cv_source_dce_dce_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
     (from_ast_ast_dec v)) -/
theorem cv_source_dce_dce_decs_thm (used : fmap mlstring Unit × long_names) (v : List dec) :
    ∀ (v_1 : dec),
      (source_dce_dce_decs_pre used v →
          from_pair (from_misc_misc_app_list from_ast_ast_dec)
              (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names) (dce_decs used v) =
            cv_source_dce_dce_decs (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
              (from_list from_ast_ast_dec v)) ∧
        (source_dce_dce_dec_pre used v_1 →
          from_pair (from_misc_misc_app_list from_ast_ast_dec)
              (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names) (dce_dec used v_1) =
            cv_source_dce_dce_dec (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
              (from_ast_ast_dec v_1)) := by replayed

/- HOL4: from_list from_ast_ast_dec (compile_decs ds) = cv_source_dce_compile_decs (from_list from_ast_ast_dec ds) -/
theorem cv_source_dce_compile_decs_thm (ds : List dec) :
    from_list from_ast_ast_dec (source_dce.compile_decs ds) = cv_source_dce_compile_decs (from_list from_ast_ast_dec ds) := by replayed

/- HOL4: b2c (can_remove used v) =
  cv_source_dce_can_remove (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
    (from_ast_ast_dec v) -/
theorem cv_source_dce_can_remove_thm (used : fmap mlstring Unit × long_names) (v : dec) :
    b2c (can_remove used v) =
      cv_source_dce_can_remove (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names used)
        (from_ast_ast_dec v) := by replayed

/- HOL4: b2c (alloc_op op) = cv_source_dce_alloc_op (from_ast_ast_op op) -/
theorem cv_source_dce_alloc_op_thm (op : ast.op) :
    b2c (alloc_op op) = cv_source_dce_alloc_op (from_ast_ast_op op) := by replayed

/- HOL4: b2c (alloc_app op es) = cv_source_dce_alloc_app (from_ast_ast_op op) (from_list from_ast_ast_exp es) -/
theorem cv_source_dce_alloc_app_thm (op : ast.op) (es : List ast.exp) :
    b2c (alloc_app op es) = cv_source_dce_alloc_app (from_ast_ast_op op) (from_list from_ast_ast_exp es) := by replayed

/- HOL4: source_dce_add_name_pre v0 v ⇒
  from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (add_name v0 v) =
  cv_source_dce_add_name (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v0)
    (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) -/
theorem cv_source_dce_add_name_thm (v0 : fmap mlstring Unit × long_names) (v : «namespace».id mlstring mlstring) :
    source_dce_add_name_pre v0 v →
      from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names (add_name v0 v) =
        cv_source_dce_add_name (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names v0)
          (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_option from_mlstring_mlstring_mlstring (sei_rename_opt v) =
  cv_sei_rename_opt (from_option from_mlstring_mlstring_mlstring v) -/
theorem cv_sei_rename_opt_thm (v : Option mlstring) :
    from_option from_mlstring_mlstring_mlstring (sei_rename_opt v) =
      cv_sei_rename_opt (from_option from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: b2c (sei_is_eval op) = cv_sei_is_eval (from_ast_ast_op op) -/
theorem cv_sei_is_eval_thm (op : ast.op) : b2c (sei_is_eval op) = cv_sei_is_eval (from_ast_ast_op op) := by replayed

/- HOL4: from_ast_ast_pat (sei_compile_pat_alt v) = cv_sei_compile_pat_alt (from_ast_ast_pat v) ∧
  from_list from_ast_ast_pat (sei_compile_pats_alt v) = cv_sei_compile_pats_alt (from_list from_ast_ast_pat v) -/
theorem cv_sei_compile_pat_alt_thm (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      from_ast_ast_pat (sei_compile_pat_alt v) = cv_sei_compile_pat_alt (from_ast_ast_pat v) ∧
        from_list from_ast_ast_pat (sei_compile_pats_alt v_1) = cv_sei_compile_pats_alt (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: from_ast_ast_exp (sei_compile_exp_alt v) = cv_sei_compile_exp_alt (from_ast_ast_exp v) ∧
  from_list from_ast_ast_exp (sei_compile_exps_alt v) = cv_sei_compile_exps_alt (from_list from_ast_ast_exp v) ∧
  from_list (from_pair from_ast_ast_pat from_ast_ast_exp) (sei_compile_pes_alt v) =
  cv_sei_compile_pes_alt (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v) ∧
  from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
    (sei_compile_funs_alt v) =
  cv_sei_compile_funs_alt
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
       v) -/
theorem cv_sei_compile_exp_alt_thm (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (ast.pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      from_ast_ast_exp (sei_compile_exp_alt v) = cv_sei_compile_exp_alt (from_ast_ast_exp v) ∧
        from_list from_ast_ast_exp (sei_compile_exps_alt v_1) = cv_sei_compile_exps_alt (from_list from_ast_ast_exp v_1) ∧
          from_list (from_pair from_ast_ast_pat from_ast_ast_exp) (sei_compile_pes_alt v_2) =
              cv_sei_compile_pes_alt (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2) ∧
            from_list
                (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                (sei_compile_funs_alt v_3) =
              cv_sei_compile_funs_alt
                (from_list
                  (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                  v_3) := by replayed

/- HOL4: from_ast_ast_dec (sei_compile_dec_alt v) = cv_sei_compile_dec_alt (from_ast_ast_dec v) ∧
  from_list from_ast_ast_dec (sei_compile_decs_alt v) = cv_sei_compile_decs_alt (from_list from_ast_ast_dec v) -/
theorem cv_sei_compile_dec_alt_thm (v : dec) :
    ∀ (v_1 : List dec),
      from_ast_ast_dec (sei_compile_dec_alt v) = cv_sei_compile_dec_alt (from_ast_ast_dec v) ∧
        from_list from_ast_ast_dec (sei_compile_decs_alt v_1) = cv_sei_compile_decs_alt (from_list from_ast_ast_dec v_1) := by replayed

/- HOL4: from_ast_ast_exp (sei_app op ces) = cv_sei_app (from_ast_ast_op op) (from_list from_ast_ast_exp ces) -/
theorem cv_sei_app_thm (op : ast.op) (ces : List ast.exp) :
    from_ast_ast_exp (sei_app op ces) = cv_sei_app (from_ast_ast_op op) (from_list from_ast_ast_exp ces) := by replayed

/- HOL4: from_list cv$Num (COUNT_LIST n) = cv_rich_list_COUNT_LIST (cv$Num n) -/
theorem cv_rich_list_COUNT_LIST_thm (n : Nat) :
    from_list cv.Num (COUNT_LIST n) = cv_rich_list_COUNT_LIST (cv.Num n) := by replayed

/- HOL4: (pure_alt_pre v ⇒ b2c (pure_alt v) = cv_pure_alt (from_closLang_closLang_exp v)) ∧
  (pure_alts_pre v ⇒ b2c (pure_alts v) = cv_pure_alts (from_list from_closLang_closLang_exp v)) -/
theorem cv_pure_alt_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp),
      (pure_alt_pre v → b2c (pure_alt v) = cv_pure_alt (from_closLang_closLang_exp v)) ∧
        (pure_alts_pre v_1 → b2c (pure_alts v_1) = cv_pure_alts (from_list from_closLang_closLang_exp v_1)) := by replayed

/- HOL4: from_list from_displayLang_displayLang_sExp (ws_to_display v) =
  cv_presLang_ws_to_display (from_list (from_pair b2c from_int) v) -/
theorem cv_presLang_ws_to_display_thm (v : List (Prop × Int)) :
    from_list from_displayLang_displayLang_sExp (ws_to_display v) =
      cv_presLang_ws_to_display (from_list (from_pair b2c from_int) v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (word_to_display n) = cv_presLang_word_to_display (cv$Num n) -/
theorem cv_presLang_word_to_display_thm (n : Nat) :
    from_displayLang_displayLang_sExp (word_to_display n) = cv_presLang_word_to_display (cv.Num n) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (word_size_to_display v) =
  cv_presLang_word_size_to_display (from_ast_ast_word_size v) -/
theorem cv_presLang_word_size_to_display_thm (v : word_size) :
    from_displayLang_displayLang_sExp (word_size_to_display v) =
      cv_presLang_word_size_to_display (from_ast_ast_word_size v) := by replayed

/- HOL4: from_misc_misc_app_list from_wordLang_wordLang_prog (word_seqs z) =
  cv_presLang_word_seqs (from_wordLang_wordLang_prog z) -/
theorem cv_presLang_word_seqs_thm (z : wordLang.prog) :
    from_misc_misc_app_list from_wordLang_wordLang_prog (word_seqs z) =
      cv_presLang_word_seqs (from_wordLang_wordLang_prog z) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (word_prog_to_display v0 ns v) =
  cv_presLang_word_prog_to_display (cv$Num v0) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_wordLang_wordLang_prog v) ∧
  from_list from_displayLang_displayLang_sExp (word_prog_to_display_list k ns v) =
  cv_presLang_word_prog_to_display_list (cv$Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_list from_wordLang_wordLang_prog v) ∧
  from_displayLang_displayLang_sExp (word_prog_to_display_ret k ns v) =
  cv_presLang_word_prog_to_display_ret (cv$Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_option
       (from_pair (from_list cv$Num)
          (from_pair (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
             (from_pair from_wordLang_wordLang_prog (from_pair cv$Num cv$Num)))) v) ∧
  from_displayLang_displayLang_sExp (word_prog_to_display_handler k ns v) =
  cv_presLang_word_prog_to_display_handler (cv$Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_option (from_pair cv$Num (from_pair from_wordLang_wordLang_prog (from_pair cv$Num cv$Num))) v) -/
theorem cv_presLang_word_prog_to_display_thm (v0 : Nat) (ns : spt mlstring) (v : wordLang.prog) (k : Nat) :
    ∀ (v_1 : List wordLang.prog) (v_2 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat))
      (v_3 : Option (Nat × wordLang.prog × Nat × Nat)),
      from_displayLang_displayLang_sExp (word_prog_to_display v0 ns v) =
          cv_presLang_word_prog_to_display (cv.Num v0) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
            (from_wordLang_wordLang_prog v) ∧
        from_list from_displayLang_displayLang_sExp (word_prog_to_display_list k ns v_1) =
            cv_presLang_word_prog_to_display_list (cv.Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
              (from_list from_wordLang_wordLang_prog v_1) ∧
          from_displayLang_displayLang_sExp (word_prog_to_display_ret k ns v_2) =
              cv_presLang_word_prog_to_display_ret (cv.Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
                (from_option
                  (from_pair (from_list cv.Num)
                    (from_pair (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
                      (from_pair from_wordLang_wordLang_prog (from_pair cv.Num cv.Num))))
                  v_2) ∧
            from_displayLang_displayLang_sExp (word_prog_to_display_handler k ns v_3) =
              cv_presLang_word_prog_to_display_handler (cv.Num k)
                (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
                (from_option (from_pair cv.Num (from_pair from_wordLang_wordLang_prog (from_pair cv.Num cv.Num))) v_3) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (word_exp_to_display v) =
  cv_presLang_word_exp_to_display (from_wordLang_wordLang_exp v) ∧
  from_list from_displayLang_displayLang_sExp (word_exp_to_display_list v) =
  cv_presLang_word_exp_to_display_list (from_list from_wordLang_wordLang_exp v) -/
theorem cv_presLang_word_exp_to_display_thm (v : wordLang.exp) :
    ∀ (v_1 : List wordLang.exp),
      from_displayLang_displayLang_sExp (word_exp_to_display v) =
          cv_presLang_word_exp_to_display (from_wordLang_wordLang_exp v) ∧
        from_list from_displayLang_displayLang_sExp (word_exp_to_display_list v_1) =
          cv_presLang_word_exp_to_display_list (from_list from_wordLang_wordLang_exp v_1) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (thunk_op_to_display v) = cv_presLang_thunk_op_to_display (from_ast_ast_thunk_op v) -/
theorem cv_presLang_thunk_op_to_display_thm (v : thunk_op) :
    from_displayLang_displayLang_sExp (thunk_op_to_display v) = cv_presLang_thunk_op_to_display (from_ast_ast_thunk_op v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (thunk_mode_to_display v) =
  cv_presLang_thunk_mode_to_display (from_ast_ast_thunk_mode v) -/
theorem cv_presLang_thunk_mode_to_display_thm (v : thunk_mode) :
    from_displayLang_displayLang_sExp (thunk_mode_to_display v) =
      cv_presLang_thunk_mode_to_display (from_ast_ast_thunk_mode v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (test_to_display v) = cv_presLang_test_to_display (from_ast_ast_test v) -/
theorem cv_presLang_test_to_display_thm (v : test) :
    from_displayLang_displayLang_sExp (test_to_display v) = cv_presLang_test_to_display (from_ast_ast_test v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (string_imp s) = cv_presLang_string_imp (from_mlstring_mlstring_mlstring s) -/
theorem cv_presLang_string_imp_thm (s : mlstring) :
    from_displayLang_displayLang_sExp (string_imp s) = cv_presLang_string_imp (from_mlstring_mlstring_mlstring s) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (store_name_to_display st) =
  cv_presLang_store_name_to_display (from_stackLang_stackLang_store_name st) -/
theorem cv_presLang_store_name_to_display_thm (st : store_name) :
    from_displayLang_displayLang_sExp (store_name_to_display st) =
      cv_presLang_store_name_to_display (from_stackLang_stackLang_store_name st) := by replayed

/- HOL4: from_misc_misc_app_list from_stackLang_stackLang_prog (stack_seqs z) =
  cv_presLang_stack_seqs (from_stackLang_stackLang_prog z) -/
theorem cv_presLang_stack_seqs_thm (z : stackLang.prog) :
    from_misc_misc_app_list from_stackLang_stackLang_prog (stack_seqs z) =
      cv_presLang_stack_seqs (from_stackLang_stackLang_prog z) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (stack_prog_to_display v0 ns v) =
  cv_presLang_stack_prog_to_display (cv$Num v0) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_stackLang_stackLang_prog v) ∧
  from_list from_displayLang_displayLang_sExp (stack_prog_to_display_list k ns v) =
  cv_presLang_stack_prog_to_display_list (cv$Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_list from_stackLang_stackLang_prog v) -/
theorem cv_presLang_stack_prog_to_display_thm (v0 : Nat) (ns : spt mlstring) (v : stackLang.prog) (k : Nat) :
    ∀ (v_1 : List stackLang.prog),
      from_displayLang_displayLang_sExp (stack_prog_to_display v0 ns v) =
          cv_presLang_stack_prog_to_display (cv.Num v0) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
            (from_stackLang_stackLang_prog v) ∧
        from_list from_displayLang_displayLang_sExp (stack_prog_to_display_list k ns v_1) =
          cv_presLang_stack_prog_to_display_list (cv.Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
            (from_list from_stackLang_stackLang_prog v_1) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (source_to_display_dec d) = cv_presLang_source_to_display_dec (from_ast_ast_dec d) ∧
  from_list from_displayLang_displayLang_sExp (source_to_display_dec_list v) =
  cv_presLang_source_to_display_dec_list (from_list from_ast_ast_dec v) -/
theorem cv_presLang_source_to_display_dec_thm (d : dec) (v : List dec) :
    from_displayLang_displayLang_sExp (source_to_display_dec d) = cv_presLang_source_to_display_dec (from_ast_ast_dec d) ∧
      from_list from_displayLang_displayLang_sExp (source_to_display_dec_list v) =
        cv_presLang_source_to_display_dec_list (from_list from_ast_ast_dec v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (shift_to_display v) = cv_presLang_shift_to_display (from_ast_ast_shift v) -/
theorem cv_presLang_shift_to_display_thm (v : shift) :
    from_displayLang_displayLang_sExp (shift_to_display v) = cv_presLang_shift_to_display (from_ast_ast_shift v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (separate_lines name xs) =
  cv_presLang_separate_lines (from_mlstring_mlstring_mlstring name) (from_list from_displayLang_displayLang_sExp xs) -/
theorem cv_presLang_separate_lines_thm (name : mlstring) (xs : List sExp) :
    from_displayLang_displayLang_sExp (separate_lines name xs) =
      cv_presLang_separate_lines (from_mlstring_mlstring_mlstring name) (from_list from_displayLang_displayLang_sExp xs) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (prim_type_to_display v) =
  cv_presLang_prim_type_to_display (from_ast_ast_prim_type v) -/
theorem cv_presLang_prim_type_to_display_thm (v : prim_type) :
    from_displayLang_displayLang_sExp (prim_type_to_display v) =
      cv_presLang_prim_type_to_display (from_ast_ast_prim_type v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (pat_to_display c) = cv_presLang_pat_to_display (from_ast_ast_pat c) ∧
  from_list from_displayLang_displayLang_sExp (pat_to_display_list v) =
  cv_presLang_pat_to_display_list (from_list from_ast_ast_pat v) -/
theorem cv_presLang_pat_to_display_thm (c : ast.pat) (v : List ast.pat) :
    from_displayLang_displayLang_sExp (pat_to_display c) = cv_presLang_pat_to_display (from_ast_ast_pat c) ∧
      from_list from_displayLang_displayLang_sExp (pat_to_display_list v) =
        cv_presLang_pat_to_display_list (from_list from_ast_ast_pat v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (opw_to_display v) =
  cv_presLang_opw_to_display (from_backend_common_backend_common_opw v) -/
theorem cv_presLang_opw_to_display_thm (v : opw) :
    from_displayLang_displayLang_sExp (opw_to_display v) =
      cv_presLang_opw_to_display (from_backend_common_backend_common_opw v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (opt_con_to_display ocon) =
  cv_presLang_opt_con_to_display (from_option (from_pair cv$Num (from_option cv$Num)) ocon) -/
theorem cv_presLang_opt_con_to_display_thm (ocon : Option (Nat × Option Nat)) :
    from_displayLang_displayLang_sExp (opt_con_to_display ocon) =
      cv_presLang_opt_con_to_display (from_option (from_pair cv.Num (from_option cv.Num)) ocon) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (opb_to_display v) = cv_presLang_opb_to_display (from_ast_ast_opb v) -/
theorem cv_presLang_opb_to_display_thm (v : opb) :
    from_displayLang_displayLang_sExp (opb_to_display v) = cv_presLang_opb_to_display (from_ast_ast_opb v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (op_to_display p) = cv_presLang_op_to_display (from_ast_ast_op p) -/
theorem cv_presLang_op_to_display_thm (p : ast.op) :
    from_displayLang_displayLang_sExp (op_to_display p) = cv_presLang_op_to_display (from_ast_ast_op p) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (num_to_varn n) = cv_presLang_num_to_varn (cv$Num n) -/
theorem cv_presLang_num_to_varn_thm (n : Nat) :
    from_mlstring_mlstring_mlstring (num_to_varn n) = cv_presLang_num_to_varn (cv.Num n) := by replayed

/- HOL4: presLang_num_to_varn_list_pre h n ⇒
  from_list from_mlstring_mlstring_mlstring (num_to_varn_list h n) = cv_presLang_num_to_varn_list (cv$Num h) (cv$Num n) -/
theorem cv_presLang_num_to_varn_list_thm (h : Nat) (n : Nat) :
    presLang_num_to_varn_list_pre h n →
      from_list from_mlstring_mlstring_mlstring (num_to_varn_list h n) =
        cv_presLang_num_to_varn_list (cv.Num h) (cv.Num n) := by replayed

/- HOL4: presLang_num_to_varn_aux_pre n ⇒ from_list from_char (num_to_varn_aux n) = cv_presLang_num_to_varn_aux (cv$Num n) -/
theorem cv_presLang_num_to_varn_aux_thm (n : Nat) :
    presLang_num_to_varn_aux_pre n → from_list from_char (num_to_varn_aux n) = cv_presLang_num_to_varn_aux (cv.Num n) := by replayed

/- HOL4: presLang_num_to_hex_pre n ⇒ from_list from_char (num_to_hex n) = cv_presLang_num_to_hex (cv$Num n) -/
theorem cv_presLang_num_to_hex_thm (n : Nat) :
    presLang_num_to_hex_pre n → from_list from_char (num_to_hex n) = cv_presLang_num_to_hex (cv.Num n) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (num_to_hex_mlstring n) = cv_presLang_num_to_hex_mlstring (cv$Num n) -/
theorem cv_presLang_num_to_hex_mlstring_thm (n : Nat) :
    from_mlstring_mlstring_mlstring (num_to_hex_mlstring n) = cv_presLang_num_to_hex_mlstring (cv.Num n) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (num_to_display n) = cv_presLang_num_to_display (cv$Num n) -/
theorem cv_presLang_num_to_display_thm (n : Nat) :
    from_displayLang_displayLang_sExp (num_to_display n) = cv_presLang_num_to_display (cv.Num n) := by replayed

/- HOL4:  [..]
from_displayLang_displayLang_sExp (num_sets_to_display v) =
  cv_presLang_num_sets_to_display (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) v) -/
theorem cv_presLang_num_sets_to_display_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (t_a : cv → α) (f_b : β → cv) (t_b : cv → β) (v : spt α × spt β) :
    from_to f_a t_a →
      from_to f_b t_b →
        from_displayLang_displayLang_sExp (num_sets_to_display v) =
          cv_presLang_num_sets_to_display (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) v) := by replayed

/- HOL4:  [.]
from_displayLang_displayLang_sExp (num_set_to_display ns) =
  cv_presLang_num_set_to_display (from_sptree_sptree_spt f_a ns) -/
theorem cv_presLang_num_set_to_display_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (ns : spt α) :
    from_to f_a t_a →
      from_displayLang_displayLang_sExp (num_set_to_display ns) =
        cv_presLang_num_set_to_display (from_sptree_sptree_spt f_a ns) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (lop_to_display v) = cv_presLang_lop_to_display (from_ast_ast_lop v) -/
theorem cv_presLang_lop_to_display_thm (v : lop) :
    from_displayLang_displayLang_sExp (lop_to_display v) = cv_presLang_lop_to_display (from_ast_ast_lop v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (lit_to_display v) = cv_presLang_lit_to_display (from_ast_ast_lit v) -/
theorem cv_presLang_lit_to_display_thm (v : ast.lit) :
    from_displayLang_displayLang_sExp (lit_to_display v) = cv_presLang_lit_to_display (from_ast_ast_lit v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (item_with_word name n) =
  cv_presLang_item_with_word (from_mlstring_mlstring_mlstring name) (cv$Num n) -/
theorem cv_presLang_item_with_word_thm (name : mlstring) (n : Nat) :
    from_displayLang_displayLang_sExp (item_with_word name n) =
      cv_presLang_item_with_word (from_mlstring_mlstring_mlstring name) (cv.Num n) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (item_with_nums name ns) =
  cv_presLang_item_with_nums (from_mlstring_mlstring_mlstring name) (from_list cv$Num ns) -/
theorem cv_presLang_item_with_nums_thm (name : mlstring) (ns : List Nat) :
    from_displayLang_displayLang_sExp (item_with_nums name ns) =
      cv_presLang_item_with_nums (from_mlstring_mlstring_mlstring name) (from_list cv.Num ns) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (item_with_num name n) =
  cv_presLang_item_with_num (from_mlstring_mlstring_mlstring name) (cv$Num n) -/
theorem cv_presLang_item_with_num_thm (name : mlstring) (n : Nat) :
    from_displayLang_displayLang_sExp (item_with_num name n) =
      cv_presLang_item_with_num (from_mlstring_mlstring_mlstring name) (cv.Num n) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (int_to_display i) = cv_presLang_int_to_display (from_int i) -/
theorem cv_presLang_int_to_display_thm (i : Int) :
    from_displayLang_displayLang_sExp (int_to_display i) = cv_presLang_int_to_display (from_int i) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (id_to_display v) =
  cv_presLang_id_to_display
    (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) -/
theorem cv_presLang_id_to_display_thm (v : «namespace».id mlstring mlstring) :
    from_displayLang_displayLang_sExp (id_to_display v) =
      cv_presLang_id_to_display
        (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (fp_uop_to_display op) = cv_presLang_fp_uop_to_display (from_fpSem_fpSem_fp_uop op) -/
theorem cv_presLang_fp_uop_to_display_thm (op : fp_uop) :
    from_displayLang_displayLang_sExp (fp_uop_to_display op) = cv_presLang_fp_uop_to_display (from_fpSem_fpSem_fp_uop op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (fp_top_to_display op) = cv_presLang_fp_top_to_display (from_fpSem_fpSem_fp_top op) -/
theorem cv_presLang_fp_top_to_display_thm (op : fp_top) :
    from_displayLang_displayLang_sExp (fp_top_to_display op) = cv_presLang_fp_top_to_display (from_fpSem_fpSem_fp_top op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (fp_cmp_to_display cmp) =
  cv_presLang_fp_cmp_to_display (from_fpSem_fpSem_fp_cmp cmp) -/
theorem cv_presLang_fp_cmp_to_display_thm (cmp : fp_cmp_t) :
    from_displayLang_displayLang_sExp (fp_cmp_to_display cmp) =
      cv_presLang_fp_cmp_to_display (from_fpSem_fpSem_fp_cmp cmp) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (fp_bop_to_display op) = cv_presLang_fp_bop_to_display (from_fpSem_fpSem_fp_bop op) -/
theorem cv_presLang_fp_bop_to_display_thm (op : fp_bop) :
    from_displayLang_displayLang_sExp (fp_bop_to_display op) = cv_presLang_fp_bop_to_display (from_fpSem_fpSem_fp_bop op) := by replayed

/- HOL4: (presLang_flat_to_display_pre v ⇒
   from_displayLang_displayLang_sExp (flat_to_display v) = cv_presLang_flat_to_display (from_flatLang_flatLang_exp v)) ∧
  (presLang_flat_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (flat_to_display_list v) =
   cv_presLang_flat_to_display_list (from_list from_flatLang_flatLang_exp v)) ∧
  (presLang_pat_flat_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (pat_flat_to_display_list v) =
   cv_presLang_pat_flat_to_display_list (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v)) ∧
  (presLang_fun_flat_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (fun_flat_to_display_list v) =
   cv_presLang_fun_flat_to_display_list
     (from_list
        (from_pair from_mlstring_mlstring_mlstring
           (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp)) v)) -/
theorem cv_presLang_flat_to_display_thm (v : flatLang.exp) :
    ∀ (v_1 : List flatLang.exp) (v_2 : List (flatLang.pat × flatLang.exp))
      (v_3 : List (mlstring × mlstring × flatLang.exp)),
      (presLang_flat_to_display_pre v →
          from_displayLang_displayLang_sExp (flat_to_display v) =
            cv_presLang_flat_to_display (from_flatLang_flatLang_exp v)) ∧
        (presLang_flat_to_display_list_pre v_1 →
            from_list from_displayLang_displayLang_sExp (flat_to_display_list v_1) =
              cv_presLang_flat_to_display_list (from_list from_flatLang_flatLang_exp v_1)) ∧
          (presLang_pat_flat_to_display_list_pre v_2 →
              from_list from_displayLang_displayLang_sExp (pat_flat_to_display_list v_2) =
                cv_presLang_pat_flat_to_display_list
                  (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v_2)) ∧
            (presLang_fun_flat_to_display_list_pre v_3 →
              from_list from_displayLang_displayLang_sExp (fun_flat_to_display_list v_3) =
                cv_presLang_fun_flat_to_display_list
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
                    v_3)) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (flat_pat_to_display p) =
  cv_presLang_flat_pat_to_display (from_flatLang_flatLang_pat p) ∧
  from_list from_displayLang_displayLang_sExp (flat_pat_to_display_list v) =
  cv_presLang_flat_pat_to_display_list (from_list from_flatLang_flatLang_pat v) -/
theorem cv_presLang_flat_pat_to_display_thm (p : flatLang.pat) (v : List flatLang.pat) :
    from_displayLang_displayLang_sExp (flat_pat_to_display p) =
        cv_presLang_flat_pat_to_display (from_flatLang_flatLang_pat p) ∧
      from_list from_displayLang_displayLang_sExp (flat_pat_to_display_list v) =
        cv_presLang_flat_pat_to_display_list (from_list from_flatLang_flatLang_pat v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (flat_op_to_display op) =
  cv_presLang_flat_op_to_display (from_flatLang_flatLang_op op) -/
theorem cv_presLang_flat_op_to_display_thm (op : flatLang.op) :
    from_displayLang_displayLang_sExp (flat_op_to_display op) =
      cv_presLang_flat_op_to_display (from_flatLang_flatLang_op op) := by replayed

/- HOL4: (presLang_exp_to_display_pre c ⇒
   from_displayLang_displayLang_sExp (exp_to_display c) = cv_presLang_exp_to_display (from_ast_ast_exp c)) ∧
  (presLang_exp_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (exp_to_display_list v) =
   cv_presLang_exp_to_display_list (from_list from_ast_ast_exp v)) ∧
  (presLang_pat_exp_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (pat_exp_to_display_list v) =
   cv_presLang_pat_exp_to_display_list (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v)) ∧
  (presLang_fun_to_display_list_pre v ⇒
   from_list from_displayLang_displayLang_sExp (fun_to_display_list v) =
   cv_presLang_fun_to_display_list
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
        v)) -/
theorem cv_presLang_exp_to_display_thm (c : ast.exp) (v : List ast.exp) :
    ∀ (v_1 : List (ast.pat × ast.exp)) (v_2 : List (mlstring × mlstring × ast.exp)),
      (presLang_exp_to_display_pre c →
          from_displayLang_displayLang_sExp (exp_to_display c) = cv_presLang_exp_to_display (from_ast_ast_exp c)) ∧
        (presLang_exp_to_display_list_pre v →
            from_list from_displayLang_displayLang_sExp (exp_to_display_list v) =
              cv_presLang_exp_to_display_list (from_list from_ast_ast_exp v)) ∧
          (presLang_pat_exp_to_display_list_pre v_1 →
              from_list from_displayLang_displayLang_sExp (pat_exp_to_display_list v_1) =
                cv_presLang_pat_exp_to_display_list (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_1)) ∧
            (presLang_fun_to_display_list_pre v_2 →
              from_list from_displayLang_displayLang_sExp (fun_to_display_list v_2) =
                cv_presLang_fun_to_display_list
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                    v_2)) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (empty_item name) = cv_presLang_empty_item (from_mlstring_mlstring_mlstring name) -/
theorem cv_presLang_empty_item_thm (name : mlstring) :
    from_displayLang_displayLang_sExp (empty_item name) = cv_presLang_empty_item (from_mlstring_mlstring_mlstring name) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (div_round_to_display v) =
  cv_presLang_div_round_to_display (from_ast_ast_div_round v) -/
theorem cv_presLang_div_round_to_display_thm (v : div_round) :
    from_displayLang_displayLang_sExp (div_round_to_display v) =
      cv_presLang_div_round_to_display (from_ast_ast_div_round v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (display_num_as_varn n) = cv_presLang_display_num_as_varn (cv$Num n) -/
theorem cv_presLang_display_num_as_varn_thm (n : Nat) :
    from_displayLang_displayLang_sExp (display_num_as_varn n) = cv_presLang_display_num_as_varn (cv.Num n) := by replayed

/- HOL4: from_misc_misc_app_list from_dataLang_dataLang_prog (data_seqs z) =
  cv_presLang_data_seqs (from_dataLang_dataLang_prog z) -/
theorem cv_presLang_data_seqs_thm (z : dataLang.prog) :
    from_misc_misc_app_list from_dataLang_dataLang_prog (data_seqs z) =
      cv_presLang_data_seqs (from_dataLang_dataLang_prog z) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (data_prog_to_display v ns prog) =
  cv_presLang_data_prog_to_display (cv$Num v) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_dataLang_dataLang_prog prog) ∧
  from_list from_displayLang_displayLang_sExp (data_prog_to_display_list k ns v) =
  cv_presLang_data_prog_to_display_list (cv$Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_list from_dataLang_dataLang_prog v) -/
theorem cv_presLang_data_prog_to_display_thm (v : Nat) (ns : spt mlstring) (prog : dataLang.prog) (k : Nat) :
    ∀ (v_1 : List dataLang.prog),
      from_displayLang_displayLang_sExp (data_prog_to_display v ns prog) =
          cv_presLang_data_prog_to_display (cv.Num v) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
            (from_dataLang_dataLang_prog prog) ∧
        from_list from_displayLang_displayLang_sExp (data_prog_to_display_list k ns v_1) =
          cv_presLang_data_prog_to_display_list (cv.Num k) (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
            (from_list from_dataLang_dataLang_prog v_1) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (const_to_display v) = cv_presLang_const_to_display (from_closLang_closLang_const v) ∧
  from_list from_displayLang_displayLang_sExp (const_to_display_list v) =
  cv_presLang_const_to_display_list (from_list from_closLang_closLang_const v) -/
theorem cv_presLang_const_to_display_thm (v : const) :
    ∀ (v_1 : List const),
      from_displayLang_displayLang_sExp (const_to_display v) =
          cv_presLang_const_to_display (from_closLang_closLang_const v) ∧
        from_list from_displayLang_displayLang_sExp (const_to_display_list v_1) =
          cv_presLang_const_to_display_list (from_list from_closLang_closLang_const v_1) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (const_part_to_display v) =
  cv_presLang_const_part_to_display (from_closLang_closLang_const_part v) -/
theorem cv_presLang_const_part_to_display_thm (v : const_part) :
    from_displayLang_displayLang_sExp (const_part_to_display v) =
      cv_presLang_const_part_to_display (from_closLang_closLang_const_part v) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (commas v) = cv_presLang_commas (from_list from_mlstring_mlstring_mlstring v) -/
theorem cv_presLang_commas_thm (v : List mlstring) :
    from_mlstring_mlstring_mlstring (commas v) = cv_presLang_commas (from_list from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: (presLang_clos_to_display_pre ns h v ⇒
   from_displayLang_displayLang_sExp (clos_to_display ns h v) =
   cv_presLang_clos_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_closLang_closLang_exp v)) ∧
  (presLang_clos_to_display_list_pre ns h v ⇒
   from_list from_displayLang_displayLang_sExp (clos_to_display_list ns h v) =
   cv_presLang_clos_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_list from_closLang_closLang_exp v)) ∧
  (presLang_clos_to_display_lets_pre ns h i v ⇒
   from_list from_displayLang_displayLang_sExp (clos_to_display_lets ns h i v) =
   cv_presLang_clos_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h) (cv$Num i)
     (from_list from_closLang_closLang_exp v)) ∧
  (presLang_clos_to_display_letrecs_pre ns h i len v ⇒
   from_list from_displayLang_displayLang_sExp (clos_to_display_letrecs ns h i len v) =
   cv_presLang_clos_to_display_letrecs (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h) (cv$Num i)
     (cv$Num len) (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_presLang_clos_to_display_thm (ns : spt mlstring) (h : Nat) (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (i len : Nat) (v_2 : List (Nat × closLang.exp)),
      (presLang_clos_to_display_pre ns h v →
          from_displayLang_displayLang_sExp (clos_to_display ns h v) =
            cv_presLang_clos_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
              (from_closLang_closLang_exp v)) ∧
        (presLang_clos_to_display_list_pre ns h v_1 →
            from_list from_displayLang_displayLang_sExp (clos_to_display_list ns h v_1) =
              cv_presLang_clos_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                (from_list from_closLang_closLang_exp v_1)) ∧
          (presLang_clos_to_display_lets_pre ns h i v_1 →
              from_list from_displayLang_displayLang_sExp (clos_to_display_lets ns h i v_1) =
                cv_presLang_clos_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                  (cv.Num i) (from_list from_closLang_closLang_exp v_1)) ∧
            (presLang_clos_to_display_letrecs_pre ns h i len v_2 →
              from_list from_displayLang_displayLang_sExp (clos_to_display_letrecs ns h i len v_2) =
                cv_presLang_clos_to_display_letrecs (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                  (cv.Num i) (cv.Num len) (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (clos_op_to_display ns op) =
  cv_presLang_clos_op_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
    (from_closLang_closLang_op op) -/
theorem cv_presLang_clos_op_to_display_thm (ns : spt mlstring) (op : closLang.op) :
    from_displayLang_displayLang_sExp (clos_op_to_display ns op) =
      cv_presLang_clos_op_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns)
        (from_closLang_closLang_op op) := by replayed

/- HOL4: (presLang_bvl_to_display_pre ns h v ⇒
   from_displayLang_displayLang_sExp (bvl_to_display ns h v) =
   cv_presLang_bvl_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_bvl_bvl_exp v)) ∧
  (presLang_bvl_to_display_list_pre ns h v ⇒
   from_list from_displayLang_displayLang_sExp (bvl_to_display_list ns h v) =
   cv_presLang_bvl_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_list from_bvl_bvl_exp v)) ∧
  (presLang_bvl_to_display_lets_pre ns h i v ⇒
   from_list from_displayLang_displayLang_sExp (bvl_to_display_lets ns h i v) =
   cv_presLang_bvl_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h) (cv$Num i)
     (from_list from_bvl_bvl_exp v)) -/
theorem cv_presLang_bvl_to_display_thm (ns : spt mlstring) (h : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp) (i : Nat),
      (presLang_bvl_to_display_pre ns h v →
          from_displayLang_displayLang_sExp (bvl_to_display ns h v) =
            cv_presLang_bvl_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
              (from_bvl_bvl_exp v)) ∧
        (presLang_bvl_to_display_list_pre ns h v_1 →
            from_list from_displayLang_displayLang_sExp (bvl_to_display_list ns h v_1) =
              cv_presLang_bvl_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                (from_list from_bvl_bvl_exp v_1)) ∧
          (presLang_bvl_to_display_lets_pre ns h i v_1 →
            from_list from_displayLang_displayLang_sExp (bvl_to_display_lets ns h i v_1) =
              cv_presLang_bvl_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                (cv.Num i) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: (presLang_bvi_to_display_pre ns h v ⇒
   from_displayLang_displayLang_sExp (bvi_to_display ns h v) =
   cv_presLang_bvi_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_bvi_bvi_exp v)) ∧
  (presLang_bvi_to_display_list_pre ns h v ⇒
   from_list from_displayLang_displayLang_sExp (bvi_to_display_list ns h v) =
   cv_presLang_bvi_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h)
     (from_list from_bvi_bvi_exp v)) ∧
  (presLang_bvi_to_display_lets_pre ns h i v ⇒
   from_list from_displayLang_displayLang_sExp (bvi_to_display_lets ns h i v) =
   cv_presLang_bvi_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv$Num h) (cv$Num i)
     (from_list from_bvi_bvi_exp v)) -/
theorem cv_presLang_bvi_to_display_thm (ns : spt mlstring) (h : Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp) (i : Nat),
      (presLang_bvi_to_display_pre ns h v →
          from_displayLang_displayLang_sExp (bvi_to_display ns h v) =
            cv_presLang_bvi_to_display (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
              (from_bvi_bvi_exp v)) ∧
        (presLang_bvi_to_display_list_pre ns h v_1 →
            from_list from_displayLang_displayLang_sExp (bvi_to_display_list ns h v_1) =
              cv_presLang_bvi_to_display_list (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                (from_list from_bvi_bvi_exp v_1)) ∧
          (presLang_bvi_to_display_lets_pre ns h i v_1 →
            from_list from_displayLang_displayLang_sExp (bvi_to_display_lets ns h i v_1) =
              cv_presLang_bvi_to_display_lets (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (cv.Num h)
                (cv.Num i) (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (bool_to_display b) = cv_presLang_bool_to_display (b2c b) -/
theorem cv_presLang_bool_to_display_thm (b : Prop) :
    from_displayLang_displayLang_sExp (bool_to_display b) = cv_presLang_bool_to_display (b2c b) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (attach_name ns v) =
  cv_presLang_attach_name (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (from_option cv$Num v) -/
theorem cv_presLang_attach_name_thm (ns : spt mlstring) (v : Option Nat) :
    from_mlstring_mlstring_mlstring (attach_name ns v) =
      cv_presLang_attach_name (from_sptree_sptree_spt from_mlstring_mlstring_mlstring ns) (from_option cv.Num v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (ast_t_to_display c) = cv_presLang_ast_t_to_display (from_ast_ast_ast_t c) ∧
  from_list from_displayLang_displayLang_sExp (ast_t_to_display_list v) =
  cv_presLang_ast_t_to_display_list (from_list from_ast_ast_ast_t v) -/
theorem cv_presLang_ast_t_to_display_thm (c : ast_t) (v : List ast_t) :
    from_displayLang_displayLang_sExp (ast_t_to_display c) = cv_presLang_ast_t_to_display (from_ast_ast_ast_t c) ∧
      from_list from_displayLang_displayLang_sExp (ast_t_to_display_list v) =
        cv_presLang_ast_t_to_display_list (from_list from_ast_ast_ast_t v) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_reg_imm_to_display reg_imm) =
  cv_presLang_asm_reg_imm_to_display (from_asm_asm_reg_imm reg_imm) -/
theorem cv_presLang_asm_reg_imm_to_display_thm (reg_imm : asm.reg_imm) :
    from_displayLang_displayLang_sExp (asm_reg_imm_to_display reg_imm) =
      cv_presLang_asm_reg_imm_to_display (from_asm_asm_reg_imm reg_imm) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_memop_to_display op) = cv_presLang_asm_memop_to_display (from_asm_asm_memop op) -/
theorem cv_presLang_asm_memop_to_display_thm (op : memop) :
    from_displayLang_displayLang_sExp (asm_memop_to_display op) = cv_presLang_asm_memop_to_display (from_asm_asm_memop op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_inst_to_display inst) =
  cv_presLang_asm_inst_to_display (from_asm_asm_inst inst) -/
theorem cv_presLang_asm_inst_to_display_thm (inst : asm.inst) :
    from_displayLang_displayLang_sExp (asm_inst_to_display inst) =
      cv_presLang_asm_inst_to_display (from_asm_asm_inst inst) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_fp_to_display op) = cv_presLang_asm_fp_to_display (from_asm_asm_fp op) -/
theorem cv_presLang_asm_fp_to_display_thm (op : fp) :
    from_displayLang_displayLang_sExp (asm_fp_to_display op) = cv_presLang_asm_fp_to_display (from_asm_asm_fp op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_cmp_to_display op) = cv_presLang_asm_cmp_to_display (from_asm_asm_cmp op) -/
theorem cv_presLang_asm_cmp_to_display_thm (op : cmp) :
    from_displayLang_displayLang_sExp (asm_cmp_to_display op) = cv_presLang_asm_cmp_to_display (from_asm_asm_cmp op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_binop_to_display op) = cv_presLang_asm_binop_to_display (from_asm_asm_binop op) -/
theorem cv_presLang_asm_binop_to_display_thm (op : binop) :
    from_displayLang_displayLang_sExp (asm_binop_to_display op) = cv_presLang_asm_binop_to_display (from_asm_asm_binop op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_arith_to_display op) = cv_presLang_asm_arith_to_display (from_asm_asm_arith op) -/
theorem cv_presLang_asm_arith_to_display_thm (op : asm.arith) :
    from_displayLang_displayLang_sExp (asm_arith_to_display op) = cv_presLang_asm_arith_to_display (from_asm_asm_arith op) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (asm_addr_to_display addr) =
  cv_presLang_asm_addr_to_display (from_asm_asm_addr addr) -/
theorem cv_presLang_asm_addr_to_display_thm (addr : asm.addr) :
    from_displayLang_displayLang_sExp (asm_addr_to_display addr) =
      cv_presLang_asm_addr_to_display (from_asm_asm_addr addr) := by replayed

/- HOL4: from_displayLang_displayLang_sExp (arith_to_display v) = cv_presLang_arith_to_display (from_ast_ast_arith v) -/
theorem cv_presLang_arith_to_display_thm (v : ast.arith) :
    from_displayLang_displayLang_sExp (arith_to_display v) = cv_presLang_arith_to_display (from_ast_ast_arith v) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (add_name_hint prefix name_hint) =
  cv_presLang_add_name_hint (from_mlstring_mlstring_mlstring prefix) (from_mlstring_mlstring_mlstring name_hint) -/
theorem cv_presLang_add_name_hint_thm («prefix» : mlstring) (name_hint : mlstring) :
    from_mlstring_mlstring_mlstring (add_name_hint «prefix» name_hint) =
      cv_presLang_add_name_hint (from_mlstring_mlstring_mlstring «prefix») (from_mlstring_mlstring_mlstring name_hint) := by replayed

/- HOL4: from_source_lift_consts_source_lift_consts_lift_mode (pick_mode mode bound t) =
  cv_pick_mode (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap f_a bound)
    (from_source_lift_consts_source_lift_consts_lift_tree t) -/
theorem cv_pick_mode_thm {α : Type} [Nonempty α] (mode : lift_mode) (bound : fmap mlstring α) (t : lift_tree) (f_a : α → cv) :
    from_source_lift_consts_source_lift_consts_lift_mode (pick_mode mode bound t) =
      cv_pick_mode (from_source_lift_consts_source_lift_consts_lift_mode mode) (from_mlstring_fmap f_a bound)
        (from_source_lift_consts_source_lift_consts_lift_tree t) := by replayed

/- HOL4: from_list f_a (pes_pats v) = cv_pes_pats (from_list (from_pair f_a from_ast_ast_exp) v) -/
theorem cv_pes_pats_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (α × ast.exp)) :
    from_list f_a (pes_pats v) = cv_pes_pats (from_list (from_pair f_a from_ast_ast_exp) v) := by replayed

/- HOL4: from_list from_pattern_exh_pattern_exh_ctor (tag_ctors v) =
  cv_pattern_exh_tag_ctors (from_list (from_pair cv$Num cv$Num) v) -/
theorem cv_pattern_exh_tag_ctors_thm (v : List (Nat × Nat)) :
    from_list from_pattern_exh_pattern_exh_ctor (tag_ctors v) =
      cv_pattern_exh_tag_ctors (from_list (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_list (from_list from_pattern_semantics_pattern_semantics_pat) (spec_row c v) =
  cv_pattern_exh_spec_row (from_pattern_exh_pattern_exh_ctor c)
    (from_list from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_exh_spec_row_thm (c : ctor) (v : List pattern_semantics.pat) :
    from_list (from_list from_pattern_semantics_pattern_semantics_pat) (spec_row c v) =
      cv_pattern_exh_spec_row (from_pattern_exh_pattern_exh_ctor c)
        (from_list from_pattern_semantics_pattern_semantics_pat v) := by replayed

/- HOL4: from_list (from_list (from_list from_pattern_semantics_pattern_semantics_pat)) (spec_mats v rows) =
  cv_pattern_exh_spec_mats (from_list from_pattern_exh_pattern_exh_ctor v)
    (from_list (from_list from_pattern_semantics_pattern_semantics_pat) rows) -/
theorem cv_pattern_exh_spec_mats_thm (v : List ctor) (rows : List (List pattern_semantics.pat)) :
    from_list (from_list (from_list from_pattern_semantics_pattern_semantics_pat)) (spec_mats v rows) =
      cv_pattern_exh_spec_mats (from_list from_pattern_exh_pattern_exh_ctor v)
        (from_list (from_list from_pattern_semantics_pattern_semantics_pat) rows) := by replayed

/- HOL4: from_list (from_list from_pattern_semantics_pattern_semantics_pat) (spec_mat c v) =
  cv_pattern_exh_spec_mat (from_pattern_exh_pattern_exh_ctor c)
    (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) -/
theorem cv_pattern_exh_spec_mat_thm (c : ctor) (v : List (List pattern_semantics.pat)) :
    from_list (from_list from_pattern_semantics_pattern_semantics_pat) (spec_mat c v) =
      cv_pattern_exh_spec_mat (from_pattern_exh_pattern_exh_ctor c)
        (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) := by replayed

/- HOL4: from_list (from_list from_pattern_semantics_pattern_semantics_pat) (or_rows v) =
  cv_pattern_exh_or_rows (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) -/
theorem cv_pattern_exh_or_rows_thm {α : Type} [Nonempty α] (v : List (pattern_semantics.pat × α)) (f_a : α → cv) :
    from_list (from_list from_pattern_semantics_pattern_semantics_pat) (or_rows v) =
      cv_pattern_exh_or_rows (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) := by replayed

/- HOL4: from_list (from_list f_a) (mk_rows v) = cv_pattern_exh_mk_rows (from_list f_a v) -/
theorem cv_pattern_exh_mk_rows_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List α) :
    from_list (from_list f_a) (mk_rows v) = cv_pattern_exh_mk_rows (from_list f_a v) := by replayed

/- HOL4: from_list from_pattern_semantics_pattern_semantics_pat (mk_refs v) =
  cv_pattern_exh_mk_refs (from_list from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_exh_mk_refs_thm (v : List pattern_semantics.pat) :
    from_list from_pattern_semantics_pattern_semantics_pat (mk_refs v) =
      cv_pattern_exh_mk_refs (from_list from_pattern_semantics_pattern_semantics_pat v) := by replayed

/- HOL4: from_list (from_list f_a) (mk_prods v ys) = cv_pattern_exh_mk_prods (from_list f_a v) (from_list (from_list f_a) ys) -/
theorem cv_pattern_exh_mk_prods_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List α) (ys : List (List α)) :
    from_list (from_list f_a) (mk_prods v ys) = cv_pattern_exh_mk_prods (from_list f_a v) (from_list (from_list f_a) ys) := by replayed

/- HOL4: from_list from_pattern_semantics_pattern_semantics_pat (mk_conses t v) =
  cv_pattern_exh_mk_conses (from_option (from_pair cv$Num (from_option (from_list (from_pair cv$Num cv$Num)))) t)
    (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) -/
theorem cv_pattern_exh_mk_conses_thm (t : Option (Nat × Option (List (Nat × Nat)))) (v : List (List pattern_semantics.pat)) :
    from_list from_pattern_semantics_pattern_semantics_pat (mk_conses t v) =
      cv_pattern_exh_mk_conses (from_option (from_pair cv.Num (from_option (from_list (from_pair cv.Num cv.Num)))) t)
        (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) := by replayed

/- HOL4: from_list from_pattern_semantics_pattern_semantics_pat (expand v) =
  cv_pattern_exh_expand (from_pattern_semantics_pattern_semantics_pat v) ∧
  from_list (from_list from_pattern_semantics_pattern_semantics_pat) (expand_list v) =
  cv_pattern_exh_expand_list (from_list from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_exh_expand_thm (v : pattern_semantics.pat) :
    ∀ (v_1 : List pattern_semantics.pat),
      from_list from_pattern_semantics_pattern_semantics_pat (expand v) =
          cv_pattern_exh_expand (from_pattern_semantics_pattern_semantics_pat v) ∧
        from_list (from_list from_pattern_semantics_pattern_semantics_pat) (expand_list v_1) =
          cv_pattern_exh_expand_list (from_list from_pattern_semantics_pattern_semantics_pat v_1) := by replayed

/- HOL4: b2c (exh_rows rows) =
  cv_pattern_exh_exh_rows (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) rows) -/
theorem cv_pattern_exh_exh_rows_thm {α : Type} [Nonempty α] (rows : List (pattern_semantics.pat × α)) (f_a : α → cv) :
    b2c (exh_rows rows) =
      cv_pattern_exh_exh_rows (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) rows) := by replayed

/- HOL4: b2c (exh_all v) =
  cv_pattern_exh_exh_all (from_list (from_list (from_list from_pattern_semantics_pattern_semantics_pat)) v) -/
theorem cv_pattern_exh_exh_all_thm (v : List (List (List pattern_semantics.pat))) :
    b2c (exh_all v) =
      cv_pattern_exh_exh_all (from_list (from_list (from_list from_pattern_semantics_pattern_semantics_pat)) v) := by replayed

/- HOL4: from_list (from_list from_pattern_semantics_pattern_semantics_pat) (default_row v) =
  cv_pattern_exh_default_row (from_list from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_exh_default_row_thm (v : List pattern_semantics.pat) :
    from_list (from_list from_pattern_semantics_pattern_semantics_pat) (default_row v) =
      cv_pattern_exh_default_row (from_list from_pattern_semantics_pattern_semantics_pat v) := by replayed

/- HOL4: from_list (from_list from_pattern_semantics_pattern_semantics_pat) (default_mat v) =
  cv_pattern_exh_default_mat (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) -/
theorem cv_pattern_exh_default_mat_thm (v : List (List pattern_semantics.pat)) :
    from_list (from_list from_pattern_semantics_pattern_semantics_pat) (default_mat v) =
      cv_pattern_exh_default_mat (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) := by replayed

/- HOL4: from_option (from_list from_pattern_exh_pattern_exh_ctor) (ctors_of v) =
  cv_pattern_exh_ctors_of (from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_exh_ctors_of_thm (v : pattern_semantics.pat) :
    from_option (from_list from_pattern_exh_pattern_exh_ctor) (ctors_of v) =
      cv_pattern_exh_ctors_of (from_pattern_semantics_pattern_semantics_pat v) := by replayed

/- HOL4:  [.] from_list f_a (ctor_nub v) = cv_pattern_exh_ctor_nub (from_list f_a v) -/
theorem cv_pattern_exh_ctor_nub_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v : List α) :
    from_to f_a t_a → from_list f_a (ctor_nub v) = cv_pattern_exh_ctor_nub (from_list f_a v) := by replayed

/- HOL4:  [.] from_list f_a (ctor_keep v ys) = cv_pattern_exh_ctor_keep (from_list f_a v) (from_list f_a ys) -/
theorem cv_pattern_exh_ctor_keep_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v : List α) (ys : List α) :
    from_to f_a t_a → from_list f_a (ctor_keep v ys) = cv_pattern_exh_ctor_keep (from_list f_a v) (from_list f_a ys) := by replayed

/- HOL4:  [.]
from_option (from_list f_a) (ctor_inter v0 v) =
  cv_pattern_exh_ctor_inter (from_option (from_list f_a) v0) (from_option (from_list f_a) v) -/
theorem cv_pattern_exh_ctor_inter_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v0 : Option (List α)) (v : Option (List α)) :
    from_to f_a t_a →
      from_option (from_list f_a) (ctor_inter v0 v) =
        cv_pattern_exh_ctor_inter (from_option (from_list f_a) v0) (from_option (from_list f_a) v) := by replayed

/- HOL4: cv$Num (ctor_arity v) = cv_pattern_exh_ctor_arity (from_pattern_exh_pattern_exh_ctor v) -/
theorem cv_pattern_exh_ctor_arity_thm (v : ctor) :
    cv.Num (ctor_arity v) = cv_pattern_exh_ctor_arity (from_pattern_exh_pattern_exh_ctor v) := by replayed

/- HOL4: from_option (from_list from_pattern_exh_pattern_exh_ctor) (col_ctors v) =
  cv_pattern_exh_col_ctors (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) -/
theorem cv_pattern_exh_col_ctors_thm (v : List (List pattern_semantics.pat)) :
    from_option (from_list from_pattern_exh_pattern_exh_ctor) (col_ctors v) =
      cv_pattern_exh_col_ctors (from_list (from_list from_pattern_semantics_pattern_semantics_pat) v) := by replayed

/- HOL4: from_list from_pattern_semantics_pattern_semantics_pat (anys v) = cv_pattern_exh_anys (cv$Num v) -/
theorem cv_pattern_exh_anys_thm (v : Nat) :
    from_list from_pattern_semantics_pattern_semantics_pat (anys v) = cv_pattern_exh_anys (cv.Num v) := by replayed

/- HOL4: from_list (from_list f_a) (add_head x v) = cv_pattern_exh_add_head (f_a x) (from_list (from_list f_a) v) -/
theorem cv_pattern_exh_add_head_thm {α : Type} [Nonempty α] (f_a : α → cv) (x : α) (v : List (List α)) :
    from_list (from_list f_a) (add_head x v) = cv_pattern_exh_add_head (f_a x) (from_list (from_list f_a) v) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (take_until_Any v) =
  cv_pattern_comp_take_until_Any (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) -/
theorem cv_pattern_comp_take_until_Any_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (pattern_semantics.pat × α)) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (take_until_Any v) =
      cv_pattern_comp_take_until_Any (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) v) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dTree (pats_to_code v) =
  cv_pattern_comp_pats_to_code (from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv$Num) v) -/
theorem cv_pattern_comp_pats_to_code_thm (v : List (pattern_semantics.pat × Nat)) :
    from_pattern_semantics_pattern_semantics_dTree (pats_to_code v) =
      cv_pattern_comp_pats_to_code (from_list (from_pair from_pattern_semantics_pattern_semantics_pat cv.Num) v) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dGuard (pat_to_guard l v) =
  cv_pattern_comp_pat_to_guard (from_list cv$Num l) (from_pattern_semantics_pattern_semantics_pat v) ∧
  from_pattern_semantics_pattern_semantics_dGuard (pats_to_guard l k v) =
  cv_pattern_comp_pats_to_guard (from_list cv$Num l) (cv$Num k)
    (from_list from_pattern_semantics_pattern_semantics_pat v) -/
theorem cv_pattern_comp_pat_to_guard_thm (l : List Nat) (v : pattern_semantics.pat) (k : Nat) :
    ∀ (v_1 : List pattern_semantics.pat),
      from_pattern_semantics_pattern_semantics_dGuard (pat_to_guard l v) =
          cv_pattern_comp_pat_to_guard (from_list cv.Num l) (from_pattern_semantics_pattern_semantics_pat v) ∧
        from_pattern_semantics_pattern_semantics_dGuard (pats_to_guard l k v_1) =
          cv_pattern_comp_pats_to_guard (from_list cv.Num l) (cv.Num k)
            (from_list from_pattern_semantics_pattern_semantics_pat v_1) := by replayed

/- HOL4: from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (move_const_up rows) =
  cv_pattern_comp_move_const_up (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) rows) -/
theorem cv_pattern_comp_move_const_up_thm {α : Type} [Nonempty α] (f_a : α → cv) (rows : List (pattern_semantics.pat × α)) :
    from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) (move_const_up rows) =
      cv_pattern_comp_move_const_up (from_list (from_pair from_pattern_semantics_pattern_semantics_pat f_a) rows) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dTree (mk_If g p q) =
  cv_pattern_comp_mk_If (from_pattern_semantics_pattern_semantics_dGuard g)
    (from_pattern_semantics_pattern_semantics_dTree p) (from_pattern_semantics_pattern_semantics_dTree q) -/
theorem cv_pattern_comp_mk_If_thm (g : dGuard) (p : dTree) (q : dTree) :
    from_pattern_semantics_pattern_semantics_dTree (mk_If g p q) =
      cv_pattern_comp_mk_If (from_pattern_semantics_pattern_semantics_dGuard g)
        (from_pattern_semantics_pattern_semantics_dTree p) (from_pattern_semantics_pattern_semantics_dTree q) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dGuard (mk_Disj p q) =
  cv_pattern_comp_mk_Disj (from_pattern_semantics_pattern_semantics_dGuard p)
    (from_pattern_semantics_pattern_semantics_dGuard q) -/
theorem cv_pattern_comp_mk_Disj_thm (p : dGuard) (q : dGuard) :
    from_pattern_semantics_pattern_semantics_dGuard (mk_Disj p q) =
      cv_pattern_comp_mk_Disj (from_pattern_semantics_pattern_semantics_dGuard p)
        (from_pattern_semantics_pattern_semantics_dGuard q) := by replayed

/- HOL4: from_pattern_semantics_pattern_semantics_dGuard (mk_Conj p q) =
  cv_pattern_comp_mk_Conj (from_pattern_semantics_pattern_semantics_dGuard p)
    (from_pattern_semantics_pattern_semantics_dGuard q) -/
theorem cv_pattern_comp_mk_Conj_thm (p : dGuard) (q : dGuard) :
    from_pattern_semantics_pattern_semantics_dGuard (mk_Conj p q) =
      cv_pattern_comp_mk_Conj (from_pattern_semantics_pattern_semantics_dGuard p)
        (from_pattern_semantics_pattern_semantics_dGuard q) := by replayed

/- HOL4: b2c (is_True v) = cv_pattern_comp_is_True (from_pattern_semantics_pattern_semantics_dGuard v) -/
theorem cv_pattern_comp_is_True_thm (v : dGuard) :
    b2c (is_True v) = cv_pattern_comp_is_True (from_pattern_semantics_pattern_semantics_dGuard v) := by replayed

/- HOL4: b2c (is_Or_row v) = cv_pattern_comp_is_Or_row (from_pair from_pattern_semantics_pattern_semantics_pat f_a v) -/
theorem cv_pattern_comp_is_Or_row_thm {α : Type} [Nonempty α] (v : pattern_semantics.pat × α) (f_a : α → cv) :
    b2c (is_Or_row v) = cv_pattern_comp_is_Or_row (from_pair from_pattern_semantics_pattern_semantics_pat f_a v) := by replayed

/- HOL4: b2c (is_const_row v) = cv_pattern_comp_is_const_row (from_pair from_pattern_semantics_pattern_semantics_pat f_a v) -/
theorem cv_pattern_comp_is_const_row_thm {α : Type} [Nonempty α] (v : pattern_semantics.pat × α) (f_a : α → cv) :
    b2c (is_const_row v) = cv_pattern_comp_is_const_row (from_pair from_pattern_semantics_pattern_semantics_pat f_a v) := by replayed

end to_data_cv
