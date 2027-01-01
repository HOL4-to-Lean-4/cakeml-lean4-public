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

/- HOL4: from_list from_closLang_closLang_exp (remove_fvs fvs es) =
  cv_clos_fvs_remove_fvs (cv$Num fvs) (from_list from_closLang_closLang_exp es) -/
theorem cv_clos_fvs_remove_fvs_thm (fvs : Nat) (es : List closLang.exp) :
    from_list from_closLang_closLang_exp (remove_fvs fvs es) =
      cv_clos_fvs_remove_fvs (cv.Num fvs) (from_list from_closLang_closLang_exp es) := by replayed

/- HOL4: (clos_fvs_remove_fvs_sing_pre fvs v ⇒
   from_closLang_closLang_exp (remove_fvs_sing fvs v) =
   cv_clos_fvs_remove_fvs_sing (cv$Num fvs) (from_closLang_closLang_exp v)) ∧
  (clos_fvs_remove_fvs_list_pre fvs v ⇒
   from_list from_closLang_closLang_exp (remove_fvs_list fvs v) =
   cv_clos_fvs_remove_fvs_list (cv$Num fvs) (from_list from_closLang_closLang_exp v)) ∧
  (clos_fvs_remove_fvs_let_pre m fvs v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (remove_fvs_let m fvs v) =
   cv_clos_fvs_remove_fvs_let (cv$Num m) (cv$Num fvs) (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_clos_fvs_remove_fvs_sing_thm (fvs : Nat) (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (m : Nat) (v_2 : List (Nat × closLang.exp)),
      (clos_fvs_remove_fvs_sing_pre fvs v →
          from_closLang_closLang_exp (remove_fvs_sing fvs v) =
            cv_clos_fvs_remove_fvs_sing (cv.Num fvs) (from_closLang_closLang_exp v)) ∧
        (clos_fvs_remove_fvs_list_pre fvs v_1 →
            from_list from_closLang_closLang_exp (remove_fvs_list fvs v_1) =
              cv_clos_fvs_remove_fvs_list (cv.Num fvs) (from_list from_closLang_closLang_exp v_1)) ∧
          (clos_fvs_remove_fvs_let_pre m fvs v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (remove_fvs_let m fvs v_2) =
              cv_clos_fvs_remove_fvs_let (cv.Num m) (cv.Num fvs)
                (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (compile exps) = cv_clos_fvs_compile (from_list from_closLang_closLang_exp exps) -/
theorem cv_clos_fvs_compile_thm (exps : List closLang.exp) :
    from_list from_closLang_closLang_exp (clos_fvs.compile exps) =
      cv_clos_fvs_compile (from_list from_closLang_closLang_exp exps) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt from_unit) f_a (insert_each p v0 v) =
  cv_clos_call_insert_each (cv$Num p) (cv$Num v0) (from_pair (from_sptree_sptree_spt from_unit) f_a v) -/
theorem cv_clos_call_insert_each_thm {α : Type} [Nonempty α] (f_a : α → cv) (p : Nat) (v0 : Nat) (v : spt Unit × α) :
    from_pair (from_sptree_sptree_spt from_unit) f_a (insert_each p v0 v) =
      cv_clos_call_insert_each (cv.Num p) (cv.Num v0) (from_pair (from_sptree_sptree_spt from_unit) f_a v) := by replayed

/- HOL4: from_list from_closLang_closLang_exp (GENLIST_Var t i n) =
  cv_clos_call_GENLIST_Var (from_backend_common_backend_common_tra t) (cv$Num i) (cv$Num n) -/
theorem cv_clos_call_GENLIST_Var_thm (t : tra) (i : Nat) (n : Nat) :
    from_list from_closLang_closLang_exp (GENLIST_Var t i n) =
      cv_clos_call_GENLIST_Var (from_backend_common_backend_common_tra t) (cv.Num i) (cv.Num n) := by replayed

/- HOL4: from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (free xs) =
  cv_clos_call_free (from_list from_closLang_closLang_exp xs) -/
theorem cv_clos_call_free_thm (xs : List closLang.exp) :
    from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (clos_call.free xs) =
      cv_clos_call_free (from_list from_closLang_closLang_exp xs) := by replayed

/- HOL4: from_pair (from_list from_closLang_closLang_exp)
    (from_pair (from_sptree_sptree_spt from_unit)
       (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)))) (compile v x) =
  cv_clos_call_compile (b2c v) (from_list from_closLang_closLang_exp x) -/
theorem cv_clos_call_compile_thm (v : Prop) (x : List closLang.exp) :
    from_pair (from_list from_closLang_closLang_exp)
        (from_pair (from_sptree_sptree_spt from_unit)
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))))
        (clos_call.compile v x) =
      cv_clos_call_compile (b2c v) (from_list from_closLang_closLang_exp x) := by replayed

/- HOL4: from_pair f_a (from_list (from_pair cv$Num (from_pair f_b f_c))) (code_list loc v0 v) =
  cv_clos_call_code_list (cv$Num loc) (from_list (from_pair f_b f_c) v0)
    (from_pair f_a (from_list (from_pair cv$Num (from_pair f_b f_c))) v) -/
theorem cv_clos_call_code_list_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (loc : Nat) (v0 : List (β × γ)) (v : α × List (Nat × β × γ)) :
    from_pair f_a (from_list (from_pair cv.Num (from_pair f_b f_c))) (code_list loc v0 v) =
      cv_clos_call_code_list (cv.Num loc) (from_list (from_pair f_b f_c) v0)
        (from_pair f_a (from_list (from_pair cv.Num (from_pair f_b f_c))) v) := by replayed

/- HOL4: b2c (closed x) = cv_clos_call_closed (from_closLang_closLang_exp x) -/
theorem cv_clos_call_closed_thm (x : closLang.exp) :
    b2c (clos_call.closed x) = cv_clos_call_closed (from_closLang_closLang_exp x) := by replayed

/- HOL4: from_pair (from_list from_closLang_closLang_exp)
    (from_pair (from_sptree_sptree_spt from_unit)
       (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)))) (calls es g) =
  cv_clos_call_calls (from_list from_closLang_closLang_exp es)
    (from_pair (from_sptree_sptree_spt from_unit)
       (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) g) -/
theorem cv_clos_call_calls_thm (es : List closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)) :
    from_pair (from_list from_closLang_closLang_exp)
        (from_pair (from_sptree_sptree_spt from_unit)
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))))
        (calls es g) =
      cv_clos_call_calls (from_list from_closLang_closLang_exp es)
        (from_pair (from_sptree_sptree_spt from_unit)
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) g) := by replayed

/- HOL4: (clos_call_calls_sing_pre v g ⇒
   from_pair from_closLang_closLang_exp
     (from_pair (from_sptree_sptree_spt from_unit)
        (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)))) (calls_sing v g) =
   cv_clos_call_calls_sing (from_closLang_closLang_exp v)
     (from_pair (from_sptree_sptree_spt from_unit)
        (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) g)) ∧
  (clos_call_calls_sing_list_pre v g ⇒
   from_pair (from_list from_closLang_closLang_exp)
     (from_pair (from_sptree_sptree_spt from_unit)
        (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)))) (calls_sing_list v g) =
   cv_clos_call_calls_sing_list (from_list from_closLang_closLang_exp v)
     (from_pair (from_sptree_sptree_spt from_unit)
        (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) g)) -/
theorem cv_clos_call_calls_sing_thm (v : closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)) :
    ∀ (v_1 : List closLang.exp),
      (clos_call_calls_sing_pre v g →
          from_pair from_closLang_closLang_exp
              (from_pair (from_sptree_sptree_spt from_unit)
                (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))))
              (calls_sing v g) =
            cv_clos_call_calls_sing (from_closLang_closLang_exp v)
              (from_pair (from_sptree_sptree_spt from_unit)
                (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) g)) ∧
        (clos_call_calls_sing_list_pre v_1 g →
          from_pair (from_list from_closLang_closLang_exp)
              (from_pair (from_sptree_sptree_spt from_unit)
                (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))))
              (calls_sing_list v_1 g) =
            cv_clos_call_calls_sing_list (from_list from_closLang_closLang_exp v_1)
              (from_pair (from_sptree_sptree_spt from_unit)
                (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) g)) := by replayed

/- HOL4: from_list (from_pair cv$Num from_closLang_closLang_exp) (calls_list t i loc v) =
  cv_clos_call_calls_list (from_backend_common_backend_common_tra t) (cv$Num i) (cv$Num loc)
    (from_list (from_pair cv$Num f_a) v) -/
theorem cv_clos_call_calls_list_thm {α : Type} [Nonempty α] (t : tra) (i : Nat) (loc : Nat) (v : List (Nat × α)) (f_a : α → cv) :
    from_list (from_pair cv.Num from_closLang_closLang_exp) (calls_list t i loc v) =
      cv_clos_call_calls_list (from_backend_common_backend_common_tra t) (cv.Num i) (cv.Num loc)
        (from_list (from_pair cv.Num f_a) v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num (shifted_env n v) = cv_clos_annotate_shifted_env (cv$Num n) (from_list cv$Num v) -/
theorem cv_clos_annotate_shifted_env_thm (n : Nat) (v : List Nat) :
    from_sptree_sptree_spt cv.Num (shifted_env n v) = cv_clos_annotate_shifted_env (cv.Num n) (from_list cv.Num v) := by replayed

/- HOL4: (clos_annotate_shift_sing_pre v m l i ⇒
   from_closLang_closLang_exp (shift_sing v m l i) =
   cv_clos_annotate_shift_sing (from_closLang_closLang_exp v) (cv$Num m) (cv$Num l) (from_sptree_sptree_spt cv$Num i)) ∧
  (clos_annotate_shift_list_pre v m l i ⇒
   from_list from_closLang_closLang_exp (shift_list v m l i) =
   cv_clos_annotate_shift_list (from_list from_closLang_closLang_exp v) (cv$Num m) (cv$Num l)
     (from_sptree_sptree_spt cv$Num i)) ∧
  (clos_annotate_shift_letrec_pre fns_len k new_i v ⇒
   from_list (from_pair cv$Num from_closLang_closLang_exp) (shift_letrec fns_len k new_i v) =
   cv_clos_annotate_shift_letrec (cv$Num fns_len) (cv$Num k) (from_sptree_sptree_spt cv$Num new_i)
     (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_clos_annotate_shift_sing_thm (v : closLang.exp) (m : Nat) (l : Nat) (i : spt Nat) :
    ∀ (v_1 : List closLang.exp) (fns_len k : Nat) (new_i : spt Nat) (v_2 : List (Nat × closLang.exp)),
      (clos_annotate_shift_sing_pre v m l i →
          from_closLang_closLang_exp (shift_sing v m l i) =
            cv_clos_annotate_shift_sing (from_closLang_closLang_exp v) (cv.Num m) (cv.Num l)
              (from_sptree_sptree_spt cv.Num i)) ∧
        (clos_annotate_shift_list_pre v_1 m l i →
            from_list from_closLang_closLang_exp (shift_list v_1 m l i) =
              cv_clos_annotate_shift_list (from_list from_closLang_closLang_exp v_1) (cv.Num m) (cv.Num l)
                (from_sptree_sptree_spt cv.Num i)) ∧
          (clos_annotate_shift_letrec_pre fns_len k new_i v_2 →
            from_list (from_pair cv.Num from_closLang_closLang_exp) (shift_letrec fns_len k new_i v_2) =
              cv_clos_annotate_shift_letrec (cv.Num fns_len) (cv.Num k) (from_sptree_sptree_spt cv.Num new_i)
                (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: b2c (no_overlap v l) = cv_clos_annotate_no_overlap (cv$Num v) (from_db_vars_db_vars_db_var_set l) -/
theorem cv_clos_annotate_no_overlap_thm (v : Nat) (l : db_var_set) :
    b2c (no_overlap v l) = cv_clos_annotate_no_overlap (cv.Num v) (from_db_vars_db_vars_db_var_set l) := by replayed

/- HOL4: cv$Num (get_var m l i v) = cv_clos_annotate_get_var (f_a m) (cv$Num l) (from_sptree_sptree_spt cv$Num i) (cv$Num v) -/
theorem cv_clos_annotate_get_var_thm {α : Type} [Nonempty α] (m : α) (l : Nat) (i : spt Nat) (v : Nat) (f_a : α → cv) :
    cv.Num (get_var m l i v) = cv_clos_annotate_get_var (f_a m) (cv.Num l) (from_sptree_sptree_spt cv.Num i) (cv.Num v) := by replayed

/- HOL4: from_closLang_closLang_exp (const_0 t) = cv_clos_annotate_const_0 (from_backend_common_backend_common_tra t) -/
theorem cv_clos_annotate_const_0_thm (t : tra) :
    from_closLang_closLang_exp (const_0 t) = cv_clos_annotate_const_0 (from_backend_common_backend_common_tra t) := by replayed

/- HOL4: from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b))) (compile prog) =
  cv_clos_annotate_compile
    (from_list (from_pair f_a (from_pair cv$Num (from_pair from_closLang_closLang_exp f_b))) prog) -/
theorem cv_clos_annotate_compile_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (prog : List (α × Nat × closLang.exp × β)) :
    from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b))) (clos_annotate.compile prog) =
      cv_clos_annotate_compile
        (from_list (from_pair f_a (from_pair cv.Num (from_pair from_closLang_closLang_exp f_b))) prog) := by replayed

/- HOL4: from_closLang_closLang_exp (annotate_sing arity x) =
  cv_clos_annotate_annotate_sing (cv$Num arity) (from_closLang_closLang_exp x) -/
theorem cv_clos_annotate_annotate_sing_thm (arity : Nat) (x : closLang.exp) :
    from_closLang_closLang_exp (annotate_sing arity x) =
      cv_clos_annotate_annotate_sing (cv.Num arity) (from_closLang_closLang_exp x) := by replayed

/- HOL4: (clos_annotate_alt_free_sing_pre v ⇒
   from_pair from_closLang_closLang_exp from_db_vars_db_vars_db_var_set (alt_free_sing v) =
   cv_clos_annotate_alt_free_sing (from_closLang_closLang_exp v)) ∧
  (clos_annotate_alt_free_list_pre v ⇒
   from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (alt_free_list v) =
   cv_clos_annotate_alt_free_list (from_list from_closLang_closLang_exp v)) ∧
  (clos_annotate_alt_free_letrec_pre m v ⇒
   from_list (from_pair (from_pair cv$Num from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set)
     (alt_free_letrec m v) =
   cv_clos_annotate_alt_free_letrec (cv$Num m) (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_clos_annotate_alt_free_sing_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (m : Nat) (v_2 : List (Nat × closLang.exp)),
      (clos_annotate_alt_free_sing_pre v →
          from_pair from_closLang_closLang_exp from_db_vars_db_vars_db_var_set (alt_free_sing v) =
            cv_clos_annotate_alt_free_sing (from_closLang_closLang_exp v)) ∧
        (clos_annotate_alt_free_list_pre v_1 →
            from_pair (from_list from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set (alt_free_list v_1) =
              cv_clos_annotate_alt_free_list (from_list from_closLang_closLang_exp v_1)) ∧
          (clos_annotate_alt_free_letrec_pre m v_2 →
            from_list (from_pair (from_pair cv.Num from_closLang_closLang_exp) from_db_vars_db_vars_db_var_set)
                (alt_free_letrec m v_2) =
              cv_clos_annotate_alt_free_letrec (cv.Num m) (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: cv$Num chr_tag = cv$Num 1 -/
theorem cv_chr_tag_thm : cv.Num chr_tag = cv.Num 1 := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp ToListByte_code = cv_bvl_to_bvi_ToListByte_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_ToListByte_code_thm :
    from_pair cv.Num from_bvi_bvi_exp ToListByte_code = cv_bvl_to_bvi_ToListByte_code (cv.Num 0) := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp SumListLength_code = cv_bvl_to_bvi_SumListLength_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_SumListLength_code_thm :
    from_pair cv.Num from_bvi_bvi_exp SumListLength_code = cv_bvl_to_bvi_SumListLength_code (cv.Num 0) := by replayed

/- HOL4: from_list
    (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
    (stubs start n) = cv_bvl_to_bvi_stubs (cv$Num start) (cv$Num n) -/
theorem cv_bvl_to_bvi_stubs_thm (start : Nat) (n : Nat) :
    from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
        (stubs start n) =
      cv_bvl_to_bvi_stubs (cv.Num start) (cv.Num n) := by replayed

/- HOL4: b2c v.split_main_at_seq =
  cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_split_main_at_seq_thm (v : bvl_to_bvi.config) :
    b2c (bvl_to_bvi.recordtype.config.seldef.split_main_at_seq v) =
      cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: cv$Num v.inline_size_limit =
  cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_inline_size_limit_thm (v : bvl_to_bvi.config) :
    cv.Num (bvl_to_bvi.recordtype.config.seldef.inline_size_limit v) =
      cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: cv$Num v.exp_cut = cv_bvl_to_bvi_recordtype.config.seldef.exp_cut (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_exp_cut_thm (v : bvl_to_bvi.config) :
    cv.Num (bvl_to_bvi.recordtype.config.seldef.exp_cut v) =
      cv_bvl_to_bvi_recordtype.config.seldef.exp_cut (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: b2c v.do_tmc = cv_bvl_to_bvi_recordtype.config.seldef.do_tmc (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_do_tmc_thm (v : bvl_to_bvi.config) :
    b2c (bvl_to_bvi.recordtype.config.seldef.do_tmc v) =
      cv_bvl_to_bvi_recordtype.config.seldef.do_tmc (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: b2c v.do_tailrec = cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_do_tailrec_thm (v : bvl_to_bvi.config) :
    b2c (bvl_to_bvi.recordtype.config.seldef.do_tailrec v) =
      cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: cv$Num bvl_to_bvi_namespaces = cv$Num 4 -/
theorem cv_bvl_to_bvi_namespaces_thm : cv.Num bvl_to_bvi_namespaces = cv.Num 4 := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp ListLength_code = cv_bvl_to_bvi_ListLength_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_ListLength_code_thm :
    from_pair cv.Num from_bvi_bvi_exp ListLength_code = cv_bvl_to_bvi_ListLength_code (cv.Num 0) := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp (InitGlobals_code start n) =
  cv_bvl_to_bvi_InitGlobals_code (cv$Num start) (cv$Num n) -/
theorem cv_bvl_to_bvi_InitGlobals_code_thm (start : Nat) (n : Nat) :
    from_pair cv.Num from_bvi_bvi_exp (InitGlobals_code start n) =
      cv_bvl_to_bvi_InitGlobals_code (cv.Num start) (cv.Num n) := by replayed

/- HOL4: (bvl_to_bvi_global_count_sing_pre v ⇒
   cv$Num (global_count_sing v) = cv_bvl_to_bvi_global_count_sing (from_bvl_bvl_exp v)) ∧
  (bvl_to_bvi_global_count_list_pre v ⇒
   cv$Num (global_count_list v) = cv_bvl_to_bvi_global_count_list (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_to_bvi_global_count_sing_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_to_bvi_global_count_sing_pre v →
          cv.Num (global_count_sing v) = cv_bvl_to_bvi_global_count_sing (from_bvl_bvl_exp v)) ∧
        (bvl_to_bvi_global_count_list_pre v_1 →
          cv.Num (global_count_list v_1) = cv_bvl_to_bvi_global_count_list (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp FromListByte_code = cv_bvl_to_bvi_FromListByte_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_FromListByte_code_thm :
    from_pair cv.Num from_bvi_bvi_exp FromListByte_code = cv_bvl_to_bvi_FromListByte_code (cv.Num 0) := by replayed

/- HOL4: from_pair (from_list from_bvl_bvl_exp) from_bvl_bvl_exp (destLet v) = cv_bvl_to_bvi_destLet (from_bvl_bvl_exp v) -/
theorem cv_bvl_to_bvi_destLet_thm (v : bvl.exp) :
    from_pair (from_list from_bvl_bvl_exp) from_bvl_bvl_exp (destLet v) = cv_bvl_to_bvi_destLet (from_bvl_bvl_exp v) := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp ConcatByte_code = cv_bvl_to_bvi_ConcatByte_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_ConcatByte_code_thm :
    from_pair cv.Num from_bvi_bvi_exp ConcatByte_code = cv_bvl_to_bvi_ConcatByte_code (cv.Num 0) := by replayed

/- HOL4: from_pair cv$Num
    (from_pair
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
       (from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp))
          (from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp))
             (from_pair cv$Num (from_pair cv$Num cv$Num))))) (compile start c prog) =
  cv_bvl_to_bvi_compile (cv$Num start) (from_bvl_to_bvi_bvl_to_bvi_config c)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       prog) -/
theorem cv_bvl_to_bvi_compile_thm (start : Nat) (c : bvl_to_bvi.config) (prog : List (Nat × Nat × bvl.exp × metadata)) :
    from_pair cv.Num
        (from_pair
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
          (from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp))
            (from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp))
              (from_pair cv.Num (from_pair cv.Num cv.Num)))))
        (bvl_to_bvi.compile start c prog) =
      cv_bvl_to_bvi_compile (cv.Num start) (from_bvl_to_bvi_bvl_to_bvi_config c)
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          prog) := by replayed

/- HOL4: from_pair (from_misc_misc_app_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))) cv$Num
    (compile_single n v) =
  cv_bvl_to_bvi_compile_single (cv$Num n) (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a)) v) -/
theorem cv_bvl_to_bvi_compile_single_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Nat) (v : Nat × Nat × bvl.exp × α) :
    from_pair (from_misc_misc_app_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)))) cv.Num
        (compile_single n v) =
      cv_bvl_to_bvi_compile_single (cv.Num n) (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a)) v) := by replayed

/- HOL4: from_pair cv$Num
    (from_pair
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
       cv$Num) (compile_prog start n prog) =
  cv_bvl_to_bvi_compile_prog (cv$Num start) (cv$Num n)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
       prog) -/
theorem cv_bvl_to_bvi_compile_prog_thm (start : Nat) (n : Nat) (prog : List (Nat × Nat × bvl.exp × metadata)) :
    from_pair cv.Num
        (from_pair
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
          cv.Num)
        (bvl_to_bvi.compile_prog start n prog) =
      cv_bvl_to_bvi_compile_prog (cv.Num start) (cv.Num n)
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          prog) := by replayed

/- HOL4: from_bvi_bvi_exp (compile_op op c1) =
  cv_bvl_to_bvi_compile_op (from_closLang_closLang_op op) (from_list from_bvi_bvi_exp c1) -/
theorem cv_bvl_to_bvi_compile_op_thm (op : closLang.op) (c1 : List bvi.exp) :
    from_bvi_bvi_exp (bvl_to_bvi.compile_op op c1) =
      cv_bvl_to_bvi_compile_op (from_closLang_closLang_op op) (from_list from_bvi_bvi_exp c1) := by replayed

/- HOL4: from_pair (from_misc_misc_app_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))) cv$Num
    (compile_list n v) =
  cv_bvl_to_bvi_compile_list (cv$Num n)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) v) -/
theorem cv_bvl_to_bvi_compile_list_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Nat) (v : List (Nat × Nat × bvl.exp × α)) :
    from_pair (from_misc_misc_app_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)))) cv.Num
        (bvl_to_bvi.compile_list n v) =
      cv_bvl_to_bvi_compile_list (cv.Num n)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) v) := by replayed

/- HOL4: from_bvi_bvi_exp (compile_int i) = cv_bvl_to_bvi_compile_int (from_int i) -/
theorem cv_bvl_to_bvi_compile_int_thm (i : Int) :
    from_bvi_bvi_exp (compile_int i) = cv_bvl_to_bvi_compile_int (from_int i) := by replayed

/- HOL4: (bvl_to_bvi_compile_exps_sing_pre n v ⇒
   from_pair from_bvi_bvi_exp
     (from_pair (from_misc_misc_app_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp))) cv$Num)
     (compile_exps_sing n v) = cv_bvl_to_bvi_compile_exps_sing (cv$Num n) (from_bvl_bvl_exp v)) ∧
  (bvl_to_bvi_compile_exps_list_pre n v ⇒
   from_pair (from_list from_bvi_bvi_exp)
     (from_pair (from_misc_misc_app_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp))) cv$Num)
     (compile_exps_list n v) = cv_bvl_to_bvi_compile_exps_list (cv$Num n) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_to_bvi_compile_exps_sing_thm (n : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_to_bvi_compile_exps_sing_pre n v →
          from_pair from_bvi_bvi_exp
              (from_pair (from_misc_misc_app_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp))) cv.Num)
              (compile_exps_sing n v) =
            cv_bvl_to_bvi_compile_exps_sing (cv.Num n) (from_bvl_bvl_exp v)) ∧
        (bvl_to_bvi_compile_exps_list_pre n v_1 →
          from_pair (from_list from_bvi_bvi_exp)
              (from_pair (from_misc_misc_app_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp))) cv.Num)
              (compile_exps_list n v_1) =
            cv_bvl_to_bvi_compile_exps_list (cv.Num n) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_misc_misc_app_list (from_pair cv$Num (from_pair f_a from_bvi_bvi_exp)) (compile_aux v) =
  cv_bvl_to_bvi_compile_aux (from_pair cv$Num (from_pair f_a from_bvi_bvi_exp) v) -/
theorem cv_bvl_to_bvi_compile_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : Nat × α × bvi.exp) :
    from_misc_misc_app_list (from_pair cv.Num (from_pair f_a from_bvi_bvi_exp)) (compile_aux v) =
      cv_bvl_to_bvi_compile_aux (from_pair cv.Num (from_pair f_a from_bvi_bvi_exp) v) := by replayed

/- HOL4: from_pair cv$Num from_bvi_bvi_exp AllocGlobal_code = cv_bvl_to_bvi_AllocGlobal_code (cv$Num 0) -/
theorem cv_bvl_to_bvi_AllocGlobal_code_thm :
    from_pair cv.Num from_bvi_bvi_exp AllocGlobal_code = cv_bvl_to_bvi_AllocGlobal_code (cv.Num 0) := by replayed

/- HOL4: cv$Num bvl_num_stubs = cv$Num 80 -/
theorem cv_bvl_num_stubs_thm : cv.Num bvl_num_stubs = cv.Num 80 := by replayed

/- HOL4: from_bvl_bvl_exp (mk_tick n e) = cv_bvl_mk_tick (cv$Num n) (from_bvl_bvl_exp e) -/
theorem cv_bvl_mk_tick_thm (n : Nat) (e : bvl.exp) :
    from_bvl_bvl_exp (mk_tick n e) = cv_bvl_mk_tick (cv.Num n) (from_bvl_bvl_exp e) := by replayed

/- HOL4: from_bvl_bvl_exp (JumpList n xs) = cv_bvl_jump_JumpList (cv$Num n) (from_list from_bvl_bvl_exp xs) -/
theorem cv_bvl_jump_JumpList_thm (n : Nat) (xs : List bvl.exp) :
    from_bvl_bvl_exp (JumpList n xs) = cv_bvl_jump_JumpList (cv.Num n) (from_list from_bvl_bvl_exp xs) := by replayed

/- HOL4: from_bvl_bvl_exp (Jump x xs) = cv_bvl_jump_Jump (from_bvl_bvl_exp x) (from_list from_bvl_bvl_exp xs) -/
theorem cv_bvl_jump_Jump_thm (x : bvl.exp) (xs : List bvl.exp) :
    from_bvl_bvl_exp (Jump x xs) = cv_bvl_jump_Jump (from_bvl_bvl_exp x) (from_list from_bvl_bvl_exp xs) := by replayed

/- HOL4: b2c (var_list n v0 v) = cv_bvl_inline_var_list (cv$Num n) (from_list from_bvl_bvl_exp v0) (from_list f_a v) -/
theorem cv_bvl_inline_var_list_thm {α : Type} [Nonempty α] (n : Nat) (v0 : List bvl.exp) (v : List α) (f_a : α → cv) :
    b2c (bvl_inline.var_list n v0 v) = cv_bvl_inline_var_list (cv.Num n) (from_list from_bvl_bvl_exp v0) (from_list f_a v) := by replayed

/- HOL4: (bvl_inline_tick_inline_sing_pre cs v ⇒
   from_bvl_bvl_exp (tick_inline_sing cs v) =
   cv_bvl_inline_tick_inline_sing (from_sptree_sptree_spt (from_pair f_a from_bvl_bvl_exp) cs) (from_bvl_bvl_exp v)) ∧
  (bvl_inline_tick_inline_list_pre cs v ⇒
   from_list from_bvl_bvl_exp (tick_inline_list cs v) =
   cv_bvl_inline_tick_inline_list (from_sptree_sptree_spt (from_pair f_a from_bvl_bvl_exp) cs)
     (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_inline_tick_inline_sing_thm {α : Type} [Nonempty α] (cs : spt (α × bvl.exp)) (v : bvl.exp) (f_a : α → cv) :
    ∀ (v_1 : List bvl.exp),
      (bvl_inline_tick_inline_sing_pre cs v →
          from_bvl_bvl_exp (tick_inline_sing cs v) =
            cv_bvl_inline_tick_inline_sing (from_sptree_sptree_spt (from_pair f_a from_bvl_bvl_exp) cs)
              (from_bvl_bvl_exp v)) ∧
        (bvl_inline_tick_inline_list_pre cs v_1 →
          from_list from_bvl_bvl_exp (tick_inline_list cs v_1) =
            cv_bvl_inline_tick_inline_list (from_sptree_sptree_spt (from_pair f_a from_bvl_bvl_exp) cs)
              (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: bvl_inline_tick_inline_all_pre limit cs v aux ⇒
  from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a)))) (tick_inline_all limit cs v aux) =
  cv_bvl_inline_tick_inline_all (cv$Num limit) (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) cs)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) v)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) aux) -/
theorem cv_bvl_inline_tick_inline_all_thm {α : Type} [Nonempty α] (limit : Nat) (cs : spt (Nat × bvl.exp)) (v : List (Nat × Nat × bvl.exp × α)) (aux : List (Nat × Nat × bvl.exp × α)) (f_a : α → cv) :
    bvl_inline_tick_inline_all_pre limit cs v aux →
      from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp))
          (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))))
          (tick_inline_all limit cs v aux) =
        cv_bvl_inline_tick_inline_all (cv.Num limit) (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) cs)
          (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) v)
          (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) aux) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a)))) (tick_compile_prog limit cs prog) =
  cv_bvl_inline_tick_compile_prog (cv$Num limit) (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) cs)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) prog) -/
theorem cv_bvl_inline_tick_compile_prog_thm {α : Type} [Nonempty α] (f_a : α → cv) (limit : Nat) (cs : spt (Nat × bvl.exp)) (prog : List (Nat × Nat × bvl.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))))
        (tick_compile_prog limit cs prog) =
      cv_bvl_inline_tick_compile_prog (cv.Num limit) (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) cs)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) prog) := by replayed

/- HOL4: (bvl_inline_remove_ticks_sing_pre v ⇒
   from_bvl_bvl_exp (remove_ticks_sing v) = cv_bvl_inline_remove_ticks_sing (from_bvl_bvl_exp v)) ∧
  (bvl_inline_remove_ticks_list_pre v ⇒
   from_list from_bvl_bvl_exp (remove_ticks_list v) = cv_bvl_inline_remove_ticks_list (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_inline_remove_ticks_sing_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_inline_remove_ticks_sing_pre v →
          from_bvl_bvl_exp (bvl_inline.remove_ticks_sing v) = cv_bvl_inline_remove_ticks_sing (from_bvl_bvl_exp v)) ∧
        (bvl_inline_remove_ticks_list_pre v_1 →
          from_list from_bvl_bvl_exp (bvl_inline.remove_ticks_list v_1) =
            cv_bvl_inline_remove_ticks_list (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_pair f_a (from_pair cv$Num (from_pair from_bvl_bvl_exp f_b)) (optimise split_seq cut_size v) =
  cv_bvl_inline_optimise (b2c split_seq) (cv$Num cut_size)
    (from_pair f_a (from_pair cv$Num (from_pair from_bvl_bvl_exp f_b)) v) -/
theorem cv_bvl_inline_optimise_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (split_seq : Prop) (cut_size : Nat) (v : α × Nat × bvl.exp × β) :
    from_pair f_a (from_pair cv.Num (from_pair from_bvl_bvl_exp f_b)) (bvl_inline.optimise split_seq cut_size v) =
      cv_bvl_inline_optimise (b2c split_seq) (cv.Num cut_size)
        (from_pair f_a (from_pair cv.Num (from_pair from_bvl_bvl_exp f_b)) v) := by replayed

/- HOL4: b2c (must_inline name limit e) = cv_bvl_inline_must_inline (cv$Num name) (cv$Num limit) (from_bvl_bvl_exp e) -/
theorem cv_bvl_inline_must_inline_thm (name : Nat) (limit : Nat) (e : bvl.exp) :
    b2c (must_inline name limit e) = cv_bvl_inline_must_inline (cv.Num name) (cv.Num limit) (from_bvl_bvl_exp e) := by replayed

/- HOL4: from_bvl_bvl_exp (let_op_sing x) = cv_bvl_inline_let_op_sing (from_bvl_bvl_exp x) -/
theorem cv_bvl_inline_let_op_sing_thm (x : bvl.exp) :
    from_bvl_bvl_exp (bvl_inline.let_op_sing x) = cv_bvl_inline_let_op_sing (from_bvl_bvl_exp x) := by replayed

/- HOL4: (bvl_inline_let_op_one_pre v ⇒ from_bvl_bvl_exp (let_op_one v) = cv_bvl_inline_let_op_one (from_bvl_bvl_exp v)) ∧
  (bvl_inline_let_op_list_pre v ⇒
   from_list from_bvl_bvl_exp (let_op_list v) = cv_bvl_inline_let_op_list (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_inline_let_op_one_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_inline_let_op_one_pre v → from_bvl_bvl_exp (let_op_one v) = cv_bvl_inline_let_op_one (from_bvl_bvl_exp v)) ∧
        (bvl_inline_let_op_list_pre v_1 →
          from_list from_bvl_bvl_exp (bvl_inline.let_op_list v_1) =
            cv_bvl_inline_let_op_list (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: b2c (is_small limit e) = cv_bvl_inline_is_small (cv$Num limit) (from_bvl_bvl_exp e) -/
theorem cv_bvl_inline_is_small_thm (limit : Nat) (e : bvl.exp) :
    b2c (is_small limit e) = cv_bvl_inline_is_small (cv.Num limit) (from_bvl_bvl_exp e) := by replayed

/- HOL4: (bvl_inline_is_small_sing_pre n v ⇒
   cv$Num (is_small_sing n v) = cv_bvl_inline_is_small_sing (cv$Num n) (from_bvl_bvl_exp v)) ∧
  (bvl_inline_is_small_list_pre n v ⇒
   cv$Num (is_small_list n v) = cv_bvl_inline_is_small_list (cv$Num n) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_inline_is_small_sing_thm (n : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_inline_is_small_sing_pre n v →
          cv.Num (is_small_sing n v) = cv_bvl_inline_is_small_sing (cv.Num n) (from_bvl_bvl_exp v)) ∧
        (bvl_inline_is_small_list_pre n v_1 →
          cv.Num (is_small_list n v_1) = cv_bvl_inline_is_small_list (cv.Num n) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: (bvl_inline_is_rec_sing_pre n v ⇒ b2c (is_rec_sing n v) = cv_bvl_inline_is_rec_sing (cv$Num n) (from_bvl_bvl_exp v)) ∧
  (bvl_inline_is_rec_list_pre n v ⇒
   b2c (is_rec_list n v) = cv_bvl_inline_is_rec_list (cv$Num n) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_inline_is_rec_sing_thm (n : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_inline_is_rec_sing_pre n v →
          b2c (is_rec_sing n v) = cv_bvl_inline_is_rec_sing (cv.Num n) (from_bvl_bvl_exp v)) ∧
        (bvl_inline_is_rec_list_pre n v_1 →
          b2c (is_rec_list n v_1) = cv_bvl_inline_is_rec_list (cv.Num n) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_option from_closLang_closLang_op (dest_op v args) =
  cv_bvl_inline_dest_op (from_bvl_bvl_exp v) (from_list f_a args) -/
theorem cv_bvl_inline_dest_op_thm {α : Type} [Nonempty α] (v : bvl.exp) (args : List α) (f_a : α → cv) :
    from_option from_closLang_closLang_op (bvl_inline.dest_op v args) =
      cv_bvl_inline_dest_op (from_bvl_bvl_exp v) (from_list f_a args) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))))
    (compile_prog limit split_seq cut_size prog) =
  cv_bvl_inline_compile_prog (cv$Num limit) (b2c split_seq) (cv$Num cut_size)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) prog) -/
theorem cv_bvl_inline_compile_prog_thm {α : Type} [Nonempty α] (f_a : α → cv) (limit : Nat) (split_seq : Prop) (cut_size : Nat) (prog : List (Nat × Nat × bvl.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))))
        (bvl_inline.compile_prog limit split_seq cut_size prog) =
      cv_bvl_inline_compile_prog (cv.Num limit) (b2c split_seq) (cv.Num cut_size)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) prog) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))))
    (compile_inc limit split_seq cut_size cs prog) =
  cv_bvl_inline_compile_inc (cv$Num limit) (b2c split_seq) (cv$Num cut_size)
    (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) cs)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp f_a))) prog) -/
theorem cv_bvl_inline_compile_inc_thm {α : Type} [Nonempty α] (f_a : α → cv) (limit : Nat) (split_seq : Prop) (cut_size : Nat) (cs : spt (Nat × bvl.exp)) (prog : List (Nat × Nat × bvl.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))))
        (bvl_inline.compile_inc limit split_seq cut_size cs prog) =
      cv_bvl_inline_compile_inc (cv.Num limit) (b2c split_seq) (cv.Num cut_size)
        (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) cs)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp f_a))) prog) := by replayed

/- HOL4: from_bvl_bvl_exp (SmartLet xs x) = cv_bvl_handle_SmartLet (from_list from_bvl_bvl_exp xs) (from_bvl_bvl_exp x) -/
theorem cv_bvl_handle_SmartLet_thm (xs : List bvl.exp) (x : bvl.exp) :
    from_bvl_bvl_exp (SmartLet xs x) = cv_bvl_handle_SmartLet (from_list from_bvl_bvl_exp xs) (from_bvl_bvl_exp x) := by replayed

/- HOL4: from_pair from_bvl_bvl_exp (from_pair from_db_vars_db_vars_db_var_set (from_pair cv$Num b2c))
    (OptionalLetLet_sing e env_size live s limit nr) =
  cv_bvl_handle_OptionalLetLet_sing (from_bvl_bvl_exp e) (cv$Num env_size) (from_db_vars_db_vars_db_var_set live)
    (cv$Num s) (cv$Num limit) (b2c nr) -/
theorem cv_bvl_handle_OptionalLetLet_sing_thm (e : bvl.exp) (env_size : Nat) (live : db_var_set) (s : Nat) (limit : Nat) (nr : Prop) :
    from_pair from_bvl_bvl_exp (from_pair from_db_vars_db_vars_db_var_set (from_pair cv.Num b2c))
        (OptionalLetLet_sing e env_size live s limit nr) =
      cv_bvl_handle_OptionalLetLet_sing (from_bvl_bvl_exp e) (cv.Num env_size) (from_db_vars_db_vars_db_var_set live)
        (cv.Num s) (cv.Num limit) (b2c nr) := by replayed

/- HOL4: from_bvl_bvl_exp (LetLet env_length fvs body) =
  cv_bvl_handle_LetLet (cv$Num env_length) (from_sptree_sptree_spt f_a fvs) (from_bvl_bvl_exp body) -/
theorem cv_bvl_handle_LetLet_thm {α : Type} [Nonempty α] (env_length : Nat) (fvs : spt α) (body : bvl.exp) (f_a : α → cv) :
    from_bvl_bvl_exp (LetLet env_length fvs body) =
      cv_bvl_handle_LetLet (cv.Num env_length) (from_sptree_sptree_spt f_a fvs) (from_bvl_bvl_exp body) := by replayed

/- HOL4: (bvl_handle_handle_simp_pre v ⇒ from_bvl_bvl_exp (handle_simp v) = cv_bvl_handle_handle_simp (from_bvl_bvl_exp v)) ∧
  (bvl_handle_handle_simp_list_pre v ⇒
   from_list from_bvl_bvl_exp (handle_simp_list v) = cv_bvl_handle_handle_simp_list (from_list from_bvl_bvl_exp v)) ∧
  (bvl_handle_make_handle_pre x1 x2 l ⇒
   from_bvl_bvl_exp (make_handle x1 x2 l) =
   cv_bvl_handle_make_handle (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) (cv$Num l)) -/
theorem cv_bvl_handle_handle_simp_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp) (x1 x2 : bvl.exp) (l : Nat),
      (bvl_handle_handle_simp_pre v → from_bvl_bvl_exp (handle_simp v) = cv_bvl_handle_handle_simp (from_bvl_bvl_exp v)) ∧
        (bvl_handle_handle_simp_list_pre v_1 →
            from_list from_bvl_bvl_exp (handle_simp_list v_1) =
              cv_bvl_handle_handle_simp_list (from_list from_bvl_bvl_exp v_1)) ∧
          (bvl_handle_make_handle_pre x1 x2 l →
            from_bvl_bvl_exp (make_handle x1 x2 l) =
              cv_bvl_handle_make_handle (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) (cv.Num l)) := by replayed

/- HOL4: (bvl_handle_handle_adj_vars_pre l d v ⇒
   from_bvl_bvl_exp (handle_adj_vars l d v) = cv_bvl_handle_handle_adj_vars (cv$Num l) (cv$Num d) (from_bvl_bvl_exp v)) ∧
  (bvl_handle_handle_adj_vars1_pre l d v ⇒
   from_list from_bvl_bvl_exp (handle_adj_vars1 l d v) =
   cv_bvl_handle_handle_adj_vars1 (cv$Num l) (cv$Num d) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_handle_handle_adj_vars_thm (l : Nat) (d : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_handle_handle_adj_vars_pre l d v →
          from_bvl_bvl_exp (handle_adj_vars l d v) =
            cv_bvl_handle_handle_adj_vars (cv.Num l) (cv.Num d) (from_bvl_bvl_exp v)) ∧
        (bvl_handle_handle_adj_vars1_pre l d v_1 →
          from_list from_bvl_bvl_exp (handle_adj_vars1 l d v_1) =
            cv_bvl_handle_handle_adj_vars1 (cv.Num l) (cv.Num d) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_option (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) (dest_Seq v) = cv_bvl_handle_dest_Seq (from_bvl_bvl_exp v) -/
theorem cv_bvl_handle_dest_Seq_thm (v : bvl.exp) :
    from_option (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) (dest_Seq v) = cv_bvl_handle_dest_Seq (from_bvl_bvl_exp v) := by replayed

/- HOL4: from_option from_bvl_bvl_exp (dest_handle_Raise v) = cv_bvl_handle_dest_handle_Raise (from_bvl_bvl_exp v) -/
theorem cv_bvl_handle_dest_handle_Raise_thm (v : bvl.exp) :
    from_option from_bvl_bvl_exp (dest_handle_Raise v) = cv_bvl_handle_dest_handle_Raise (from_bvl_bvl_exp v) := by replayed

/- HOL4: from_option (from_pair (from_list from_bvl_bvl_exp) from_bvl_bvl_exp) (dest_handle_Let v) =
  cv_bvl_handle_dest_handle_Let (from_bvl_bvl_exp v) -/
theorem cv_bvl_handle_dest_handle_Let_thm (v : bvl.exp) :
    from_option (from_pair (from_list from_bvl_bvl_exp) from_bvl_bvl_exp) (dest_handle_Let v) =
      cv_bvl_handle_dest_handle_Let (from_bvl_bvl_exp v) := by replayed

/- HOL4: from_option
    (from_sum (from_pair from_bvl_bvl_exp (from_pair from_bvl_bvl_exp from_bvl_bvl_exp))
       (from_pair from_bvl_bvl_exp (from_pair from_bvl_bvl_exp from_bvl_bvl_exp))) (dest_handle_If v) =
  cv_bvl_handle_dest_handle_If (from_bvl_bvl_exp v) -/
theorem cv_bvl_handle_dest_handle_If_thm (v : bvl.exp) :
    from_option
        (from_sum (from_pair from_bvl_bvl_exp (from_pair from_bvl_bvl_exp from_bvl_bvl_exp))
          (from_pair from_bvl_bvl_exp (from_pair from_bvl_bvl_exp from_bvl_bvl_exp)))
        (dest_handle_If v) =
      cv_bvl_handle_dest_handle_If (from_bvl_bvl_exp v) := by replayed

/- HOL4: (bvl_handle_compile_sing_pre l n v ⇒
   from_pair from_bvl_bvl_exp (from_pair from_db_vars_db_vars_db_var_set (from_pair cv$Num b2c)) (compile_sing l n v) =
   cv_bvl_handle_compile_sing (cv$Num l) (cv$Num n) (from_bvl_bvl_exp v)) ∧
  (bvl_handle_compile_list_pre l n v ⇒
   from_pair (from_list from_bvl_bvl_exp) (from_pair from_db_vars_db_vars_db_var_set (from_pair cv$Num b2c))
     (compile_list l n v) = cv_bvl_handle_compile_list (cv$Num l) (cv$Num n) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_handle_compile_sing_thm (l : Nat) (n : Nat) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_handle_compile_sing_pre l n v →
          from_pair from_bvl_bvl_exp (from_pair from_db_vars_db_vars_db_var_set (from_pair cv.Num b2c))
              (bvl_handle.compile_sing l n v) =
            cv_bvl_handle_compile_sing (cv.Num l) (cv.Num n) (from_bvl_bvl_exp v)) ∧
        (bvl_handle_compile_list_pre l n v_1 →
          from_pair (from_list from_bvl_bvl_exp) (from_pair from_db_vars_db_vars_db_var_set (from_pair cv.Num b2c))
              (bvl_handle.compile_list l n v_1) =
            cv_bvl_handle_compile_list (cv.Num l) (cv.Num n) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: bvl_handle_compile_seqs_pre cut_size e acc ⇒
  from_bvl_bvl_exp (compile_seqs cut_size e acc) =
  cv_bvl_handle_compile_seqs (cv$Num cut_size) (from_bvl_bvl_exp e) (from_option from_bvl_bvl_exp acc) -/
theorem cv_bvl_handle_compile_seqs_thm (cut_size : Nat) (e : bvl.exp) (acc : Option bvl.exp) :
    bvl_handle_compile_seqs_pre cut_size e acc →
      from_bvl_bvl_exp (compile_seqs cut_size e acc) =
        cv_bvl_handle_compile_seqs (cv.Num cut_size) (from_bvl_bvl_exp e) (from_option from_bvl_bvl_exp acc) := by replayed

/- HOL4: from_bvl_bvl_exp (compile_exp cut_size arity e) =
  cv_bvl_handle_compile_exp (cv$Num cut_size) (cv$Num arity) (from_bvl_bvl_exp e) -/
theorem cv_bvl_handle_compile_exp_thm (cut_size : Nat) (arity : Nat) (e : bvl.exp) :
    from_bvl_bvl_exp (bvl_handle.compile_exp cut_size arity e) =
      cv_bvl_handle_compile_exp (cv.Num cut_size) (cv.Num arity) (from_bvl_bvl_exp e) := by replayed

/- HOL4: from_bvl_bvl_exp (compile_any split_seq cut_size arity e) =
  cv_bvl_handle_compile_any (b2c split_seq) (cv$Num cut_size) (cv$Num arity) (from_bvl_bvl_exp e) -/
theorem cv_bvl_handle_compile_any_thm (split_seq : Prop) (cut_size : Nat) (arity : Nat) (e : bvl.exp) :
    from_bvl_bvl_exp (compile_any split_seq cut_size arity e) =
      cv_bvl_handle_compile_any (b2c split_seq) (cv.Num cut_size) (cv.Num arity) (from_bvl_bvl_exp e) := by replayed

/- HOL4: b2c (can_raise v) = cv_bvl_handle_can_raise (from_bvl_bvl_exp v) ∧
  b2c (can_raise1 v) = cv_bvl_handle_can_raise1 (from_list from_bvl_bvl_exp v) -/
theorem cv_bvl_handle_can_raise_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      b2c (can_raise v) = cv_bvl_handle_can_raise (from_bvl_bvl_exp v) ∧
        b2c (can_raise1 v_1) = cv_bvl_handle_can_raise1 (from_list from_bvl_bvl_exp v_1) := by replayed

/- HOL4: from_bvl_bvl_exp (SmartOp op xs) = cv_bvl_const_SmartOp (from_closLang_closLang_op op) (from_list from_bvl_bvl_exp xs) -/
theorem cv_bvl_const_SmartOp_thm (op : closLang.op) (xs : List bvl.exp) :
    from_bvl_bvl_exp (bvl_const.SmartOp op xs) =
      cv_bvl_const_SmartOp (from_closLang_closLang_op op) (from_list from_bvl_bvl_exp xs) := by replayed

/- HOL4: from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) (SmartOp_flip op x1 x2) =
  cv_bvl_const_SmartOp_flip (from_closLang_closLang_op op) (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) -/
theorem cv_bvl_const_SmartOp_flip_thm (op : closLang.op) (x1 : bvl.exp) (x2 : bvl.exp) :
    from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) (SmartOp_flip op x1 x2) =
      cv_bvl_const_SmartOp_flip (from_closLang_closLang_op op) (from_bvl_bvl_exp x1) (from_bvl_bvl_exp x2) := by replayed

/- HOL4: from_bvl_bvl_exp (SmartOp2 v) =
  cv_bvl_const_SmartOp2 (from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) v) -/
theorem cv_bvl_const_SmartOp2_thm (v : closLang.op × bvl.exp × bvl.exp) :
    from_bvl_bvl_exp (SmartOp2 v) =
      cv_bvl_const_SmartOp2 (from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_bvl_bvl_exp) v) := by replayed

/- HOL4: from_bvl_bvl_exp (SmartOp1 op x) = cv_bvl_const_SmartOp1 (from_closLang_closLang_op op) (from_bvl_bvl_exp x) -/
theorem cv_bvl_const_SmartOp1_thm (op : closLang.op) (x : bvl.exp) :
    from_bvl_bvl_exp (SmartOp1 op x) = cv_bvl_const_SmartOp1 (from_closLang_closLang_op op) (from_bvl_bvl_exp x) := by replayed

/- HOL4: from_option from_bvl_bvl_exp (extract v ys) = cv_bvl_const_extract (from_bvl_bvl_exp v) (from_list f_a ys) -/
theorem cv_bvl_const_extract_thm {α : Type} [Nonempty α] (v : bvl.exp) (ys : List α) (f_a : α → cv) :
    from_option from_bvl_bvl_exp (bvl_const.extract v ys) = cv_bvl_const_extract (from_bvl_bvl_exp v) (from_list f_a ys) := by replayed

/- HOL4: from_list (from_option from_bvl_bvl_exp) (extract_list v) = cv_bvl_const_extract_list (from_list from_bvl_bvl_exp v) -/
theorem cv_bvl_const_extract_list_thm (v : List bvl.exp) :
    from_list (from_option from_bvl_bvl_exp) (bvl_const.extract_list v) =
      cv_bvl_const_extract_list (from_list from_bvl_bvl_exp v) := by replayed

/- HOL4: from_option from_int (dest_simple v) = cv_bvl_const_dest_simple (from_bvl_bvl_exp v) -/
theorem cv_bvl_const_dest_simple_thm (v : bvl.exp) :
    from_option from_int (dest_simple v) = cv_bvl_const_dest_simple (from_bvl_bvl_exp v) := by replayed

/- HOL4: from_option from_int (dest_EqualInt v) = cv_bvl_const_dest_EqualInt (from_closLang_closLang_op v) -/
theorem cv_bvl_const_dest_EqualInt_thm (v : closLang.op) :
    from_option from_int (dest_EqualInt v) = cv_bvl_const_dest_EqualInt (from_closLang_closLang_op v) := by replayed

/- HOL4: from_bvl_bvl_exp (delete_var v) = cv_bvl_const_delete_var (from_bvl_bvl_exp v) -/
theorem cv_bvl_const_delete_var_thm (v : bvl.exp) :
    from_bvl_bvl_exp (bvl_const.delete_var v) = cv_bvl_const_delete_var (from_bvl_bvl_exp v) := by replayed

/- HOL4: (bvl_const_compile_sing_pre env v ⇒
   from_bvl_bvl_exp (compile_sing env v) =
   cv_bvl_const_compile_sing (from_list (from_option from_bvl_bvl_exp) env) (from_bvl_bvl_exp v)) ∧
  (bvl_const_compile_list_pre env v ⇒
   from_list from_bvl_bvl_exp (compile_list env v) =
   cv_bvl_const_compile_list (from_list (from_option from_bvl_bvl_exp) env) (from_list from_bvl_bvl_exp v)) -/
theorem cv_bvl_const_compile_sing_thm (env : List (Option bvl.exp)) (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      (bvl_const_compile_sing_pre env v →
          from_bvl_bvl_exp (bvl_const.compile_sing env v) =
            cv_bvl_const_compile_sing (from_list (from_option from_bvl_bvl_exp) env) (from_bvl_bvl_exp v)) ∧
        (bvl_const_compile_list_pre env v_1 →
          from_list from_bvl_bvl_exp (bvl_const.compile_list env v_1) =
            cv_bvl_const_compile_list (from_list (from_option from_bvl_bvl_exp) env) (from_list from_bvl_bvl_exp v_1)) := by replayed

/- HOL4: from_bvl_bvl_exp (compile_exp x) = cv_bvl_const_compile_exp (from_bvl_bvl_exp x) -/
theorem cv_bvl_const_compile_exp_thm (x : bvl.exp) :
    from_bvl_bvl_exp (bvl_const.compile_exp x) = cv_bvl_const_compile_exp (from_bvl_bvl_exp x) := by replayed

/- HOL4: from_option (from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_int)) (case_op_const exp) =
  cv_bvl_const_case_op_const (from_bvl_bvl_exp exp) -/
theorem cv_bvl_const_case_op_const_thm (exp : bvl.exp) :
    from_option (from_pair from_closLang_closLang_op (from_pair from_bvl_bvl_exp from_int)) (case_op_const exp) =
      cv_bvl_const_case_op_const (from_bvl_bvl_exp exp) := by replayed

/- HOL4: from_bvl_bvl_exp (Bool b) = cv_bvl_Bool (b2c b) -/
theorem cv_bvl_Bool_thm (b : Prop) : from_bvl_bvl_exp (bvl.Bool b) = cv_bvl_Bool (b2c b) := by replayed

/- HOL4: from_dataLang_dataLang_prog (optimise prog) = cv_bvi_to_data_optimise (from_dataLang_dataLang_prog prog) -/
theorem cv_bvi_to_data_optimise_thm (prog : dataLang.prog) :
    from_dataLang_dataLang_prog (bvi_to_data.optimise prog) = cv_bvi_to_data_optimise (from_dataLang_dataLang_prog prog) := by replayed

/- HOL4: from_dataLang_dataLang_prog (iAssign n1 op vs live env) =
  cv_bvi_to_data_iAssign (cv$Num n1) (from_closLang_closLang_op op) (from_list cv$Num vs) (from_list cv$Num live)
    (from_list cv$Num env) -/
theorem cv_bvi_to_data_iAssign_thm (n1 : Nat) (op : closLang.op) (vs : List Nat) (live : List Nat) (env : List Nat) :
    from_dataLang_dataLang_prog (iAssign n1 op vs live env) =
      cv_bvi_to_data_iAssign (cv.Num n1) (from_closLang_closLang_op op) (from_list cv.Num vs) (from_list cv.Num live)
        (from_list cv.Num env) := by replayed

/- HOL4: (bvi_to_data_compile_sing_pre n env tail live v ⇒
   from_pair from_dataLang_dataLang_prog (from_pair cv$Num cv$Num) (compile_sing n env tail live v) =
   cv_bvi_to_data_compile_sing (cv$Num n) (from_list cv$Num env) (b2c tail) (from_list cv$Num live) (from_bvi_bvi_exp v)) ∧
  (bvi_to_data_compile_list_pre n env live v ⇒
   from_pair from_dataLang_dataLang_prog (from_pair (from_list cv$Num) cv$Num) (compile_list n env live v) =
   cv_bvi_to_data_compile_list (cv$Num n) (from_list cv$Num env) (from_list cv$Num live) (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_to_data_compile_sing_thm (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_to_data_compile_sing_pre n env tail live v →
          from_pair from_dataLang_dataLang_prog (from_pair cv.Num cv.Num) (bvi_to_data.compile_sing n env tail live v) =
            cv_bvi_to_data_compile_sing (cv.Num n) (from_list cv.Num env) (b2c tail) (from_list cv.Num live)
              (from_bvi_bvi_exp v)) ∧
        (bvi_to_data_compile_list_pre n env live v_1 →
          from_pair from_dataLang_dataLang_prog (from_pair (from_list cv.Num) cv.Num)
              (bvi_to_data.compile_list n env live v_1) =
            cv_bvi_to_data_compile_list (cv.Num n) (from_list cv.Num env) (from_list cv.Num live)
              (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a))) (compile_prog prog) =
  cv_bvi_to_data_compile_prog (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) prog) -/
theorem cv_bvi_to_data_compile_prog_thm {α : Type} [Nonempty α] (f_a : α → cv) (prog : List (Nat × Nat × bvi.exp × α)) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a)))
        (bvi_to_data.compile_prog prog) =
      cv_bvi_to_data_compile_prog (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) prog) := by replayed

/- HOL4: from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a)) (compile_part v) =
  cv_bvi_to_data_compile_part (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)) v) -/
theorem cv_bvi_to_data_compile_part_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : Nat × Nat × bvi.exp × α) :
    from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a)) (compile_part v) =
      cv_bvi_to_data_compile_part (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)) v) := by replayed

/- HOL4: from_dataLang_dataLang_prog (compile_exp arg_count exp) =
  cv_bvi_to_data_compile_exp (cv$Num arg_count) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_to_data_compile_exp_thm (arg_count : Nat) (exp : bvi.exp) :
    from_dataLang_dataLang_prog (bvi_to_data.compile_exp arg_count exp) =
      cv_bvi_to_data_compile_exp (cv.Num arg_count) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_bvi_bvi_exp (update_cons exp_ptr exp_idx exp_val) =
  cv_bvi_tmc_update_cons (from_bvi_bvi_exp exp_ptr) (from_bvi_bvi_exp exp_idx) (from_bvi_bvi_exp exp_val) -/
theorem cv_bvi_tmc_update_cons_thm (exp_ptr : bvi.exp) (exp_idx : bvi.exp) (exp_val : bvi.exp) :
    from_bvi_bvi_exp (update_cons exp_ptr exp_idx exp_val) =
      cv_bvi_tmc_update_cons (from_bvi_bvi_exp exp_ptr) (from_bvi_bvi_exp exp_idx) (from_bvi_bvi_exp exp_val) := by replayed

/- HOL4: (bvi_tmc_subst_pre xs v ⇒
   from_option (from_pair from_bvi_bvi_exp (from_list cv$Num)) (subst xs v) =
   cv_bvi_tmc_subst (from_list from_bvi_bvi_exp xs) (from_bvi_bvi_exp v)) ∧
  (bvi_tmc_substs_pre xs v ⇒
   from_option (from_pair (from_list from_bvi_bvi_exp) (from_list cv$Num)) (substs xs v) =
   cv_bvi_tmc_substs (from_list from_bvi_bvi_exp xs) (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_tmc_subst_thm (xs : List bvi.exp) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_tmc_subst_pre xs v →
          from_option (from_pair from_bvi_bvi_exp (from_list cv.Num)) (subst xs v) =
            cv_bvi_tmc_subst (from_list from_bvi_bvi_exp xs) (from_bvi_bvi_exp v)) ∧
        (bvi_tmc_substs_pre xs v_1 →
          from_option (from_pair (from_list from_bvi_bvi_exp) (from_list cv.Num)) (substs xs v_1) =
            cv_bvi_tmc_substs (from_list from_bvi_bvi_exp xs) (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_list cv$Num (shift_vars n v) = cv_bvi_tmc_shift_vars (cv$Num n) (from_list cv$Num v) -/
theorem cv_bvi_tmc_shift_vars_thm (n : Nat) (v : List Nat) :
    from_list cv.Num (shift_vars n v) = cv_bvi_tmc_shift_vars (cv.Num n) (from_list cv.Num v) := by replayed

/- HOL4: from_bvi_tmc_bvi_tmc_call_block (shift_cb n v) = cv_bvi_tmc_shift_cb (cv$Num n) (from_bvi_tmc_bvi_tmc_call_block v) -/
theorem cv_bvi_tmc_shift_cb_thm (n : Nat) (v : call_block) :
    from_bvi_tmc_bvi_tmc_call_block (shift_cb n v) = cv_bvi_tmc_shift_cb (cv.Num n) (from_bvi_tmc_bvi_tmc_call_block v) := by replayed

/- HOL4: from_option from_bvi_bvi_exp (rewrite_wrapper loc loc_opt v0 v) =
  cv_bvi_tmc_rewrite_wrapper (cv$Num loc) (cv$Num loc_opt) (cv$Num v0) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_rewrite_wrapper_thm (loc : Nat) (loc_opt : Nat) (v0 : Nat) (v : bvi.exp) :
    from_option from_bvi_bvi_exp (rewrite_wrapper loc loc_opt v0 v) =
      cv_bvi_tmc_rewrite_wrapper (cv.Num loc) (cv.Num loc_opt) (cv.Num v0) (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_bvi_exp (rewrite_worker loc loc_opt i_old_ptr i_old_idx n v) =
  cv_bvi_tmc_rewrite_worker (cv$Num loc) (cv$Num loc_opt) (cv$Num i_old_ptr) (cv$Num i_old_idx) (cv$Num n)
    (from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_rewrite_worker_thm (loc : Nat) (loc_opt : Nat) (i_old_ptr : Nat) (i_old_idx : Nat) (n : Nat) (v : bvi.exp) :
    from_bvi_bvi_exp (rewrite_worker loc loc_opt i_old_ptr i_old_idx n v) =
      cv_bvi_tmc_rewrite_worker (cv.Num loc) (cv.Num loc_opt) (cv.Num i_old_ptr) (cv.Num i_old_idx) (cv.Num n)
        (from_bvi_bvi_exp v) := by replayed

/- HOL4: b2c (pure_op v0 v) = cv_bvi_tmc_pure_op (from_closLang_closLang_op v0) (from_list f_a v) -/
theorem cv_bvi_tmc_pure_op_thm {α : Type} [Nonempty α] (v0 : closLang.op) (v : List α) (f_a : α → cv) :
    b2c (bvi_tmc.pure_op v0 v) = cv_bvi_tmc_pure_op (from_closLang_closLang_op v0) (from_list f_a v) := by replayed

/- HOL4: b2c (pure_exp n v) = cv_bvi_tmc_pure_exp (cv$Num n) (from_bvi_bvi_exp v) ∧
  b2c (pure_exps n v) = cv_bvi_tmc_pure_exps (cv$Num n) (from_list from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_pure_exp_thm (n : Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      b2c (bvi_tmc.pure_exp n v) = cv_bvi_tmc_pure_exp (cv.Num n) (from_bvi_bvi_exp v) ∧
        b2c (pure_exps n v_1) = cv_bvi_tmc_pure_exps (cv.Num n) (from_list from_bvi_bvi_exp v_1) := by replayed

/- HOL4: from_bvi_bvi_exp (optimise_call call_ts loc_opt call_args exp_ptr exp_idx) =
  cv_bvi_tmc_optimise_call (cv$Num call_ts) (cv$Num loc_opt) (from_list cv$Num call_args) (from_bvi_bvi_exp exp_ptr)
    (from_bvi_bvi_exp exp_idx) -/
theorem cv_bvi_tmc_optimise_call_thm (call_ts : Nat) (loc_opt : Nat) (call_args : List Nat) (exp_ptr : bvi.exp) (exp_idx : bvi.exp) :
    from_bvi_bvi_exp (optimise_call call_ts loc_opt call_args exp_ptr exp_idx) =
      cv_bvi_tmc_optimise_call (cv.Num call_ts) (cv.Num loc_opt) (from_list cv.Num call_args) (from_bvi_bvi_exp exp_ptr)
        (from_bvi_bvi_exp exp_idx) := by replayed

/- HOL4: from_bvi_bvi_exp (mut_cons t l r) = cv_bvi_tmc_mut_cons (cv$Num t) (from_list cv$Num l) (from_list cv$Num r) -/
theorem cv_bvi_tmc_mut_cons_thm (t : Nat) (l : List Nat) (r : List Nat) :
    from_bvi_bvi_exp (mut_cons t l r) = cv_bvi_tmc_mut_cons (cv.Num t) (from_list cv.Num l) (from_list cv.Num r) := by replayed

/- HOL4: from_option from_bvi_bvi_exp (inline m v) = cv_bvi_tmc_inline (cv$Num m) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_inline_thm (m : Nat) (v : bvi.exp) :
    from_option from_bvi_bvi_exp (bvi_tmc.inline m v) = cv_bvi_tmc_inline (cv.Num m) (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_option from_bvi_bvi_exp (float_call n loc v) = cv_bvi_tmc_float_call (cv$Num n) (cv$Num loc) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_float_call_thm (n : Nat) (loc : Nat) (v : bvi.exp) :
    from_option from_bvi_bvi_exp (float_call n loc v) = cv_bvi_tmc_float_call (cv.Num n) (cv.Num loc) (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_option cv$Num (find_call n loc v i) =
  cv_bvi_tmc_find_call (cv$Num n) (cv$Num loc) (from_list from_bvi_bvi_exp v) (cv$Num i) -/
theorem cv_bvi_tmc_find_call_thm (n : Nat) (loc : Nat) (v : List bvi.exp) (i : Nat) :
    from_option cv.Num (find_call n loc v i) =
      cv_bvi_tmc_find_call (cv.Num n) (cv.Num loc) (from_list from_bvi_bvi_exp v) (cv.Num i) := by replayed

/- HOL4: from_bvi_bvi_exp (finalise_cons i_top_ptr) = cv_bvi_tmc_finalise_cons (cv$Num i_top_ptr) -/
theorem cv_bvi_tmc_finalise_cons_thm (i_top_ptr : Nat) :
    from_bvi_bvi_exp (finalise_cons i_top_ptr) = cv_bvi_tmc_finalise_cons (cv.Num i_top_ptr) := by replayed

/- HOL4: from_bvi_bvi_exp (fill_hole i_ptr i_idx exp) =
  cv_bvi_tmc_fill_hole (cv$Num i_ptr) (cv$Num i_idx) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tmc_fill_hole_thm (i_ptr : Nat) (i_idx : Nat) (exp : bvi.exp) :
    from_bvi_bvi_exp (fill_hole i_ptr i_idx exp) =
      cv_bvi_tmc_fill_hole (cv.Num i_ptr) (cv.Num i_idx) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_option cv$Num (dest_Cons v) = cv_bvi_tmc_dest_Cons (from_closLang_closLang_op v) -/
theorem cv_bvi_tmc_dest_Cons_thm (v : closLang.op) :
    from_option cv.Num (bvi_tmc.dest_Cons v) = cv_bvi_tmc_dest_Cons (from_closLang_closLang_op v) := by replayed

/- HOL4: from_pair cv$Num
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
    (compile_prog do_it next xs) =
  cv_bvi_tmc_compile_prog (b2c do_it) (cv$Num next)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))) xs) -/
theorem cv_bvi_tmc_compile_prog_thm (do_it : Prop) (next : Nat) (xs : List (Nat × Nat × bvi.exp × metadata)) :
    from_pair cv.Num
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
        (bvi_tmc.compile_prog do_it next xs) =
      cv_bvi_tmc_compile_prog (b2c do_it) (cv.Num next)
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
          xs) := by replayed

/- HOL4: from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (compile_exp loc next arity exp) =
  cv_bvi_tmc_compile_exp (cv$Num loc) (cv$Num next) (cv$Num arity) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tmc_compile_exp_thm (loc : Nat) (next : Nat) (arity : Nat) (exp : bvi.exp) :
    from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (bvi_tmc.compile_exp loc next arity exp) =
      cv_bvi_tmc_compile_exp (cv.Num loc) (cv.Num next) (cv.Num arity) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: bvi_tmc_compile_each_pre next v ⇒
  from_pair cv$Num
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
    (compile_each next v) =
  cv_bvi_tmc_compile_each (cv$Num next)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))) v) -/
theorem cv_bvi_tmc_compile_each_thm (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)) :
    bvi_tmc_compile_each_pre next v →
      from_pair cv.Num
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
          (bvi_tmc.compile_each next v) =
        cv_bvi_tmc_compile_each (cv.Num next)
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
            v) := by replayed

/- HOL4: from_bvi_bvi_exp (cb_to_bvi_wrapper tag left child right loc_opt) =
  cv_bvi_tmc_cb_to_bvi_wrapper (cv$Num tag) (from_list cv$Num left) (from_bvi_tmc_bvi_tmc_call_block child)
    (from_list cv$Num right) (cv$Num loc_opt) -/
theorem cv_bvi_tmc_cb_to_bvi_wrapper_thm (tag : Nat) (left : List Nat) (child : call_block) (right : List Nat) (loc_opt : Nat) :
    from_bvi_bvi_exp (cb_to_bvi_wrapper tag left child right loc_opt) =
      cv_bvi_tmc_cb_to_bvi_wrapper (cv.Num tag) (from_list cv.Num left) (from_bvi_tmc_bvi_tmc_call_block child)
        (from_list cv.Num right) (cv.Num loc_opt) := by replayed

/- HOL4: from_bvi_bvi_exp (cb_to_bvi_worker v loc_opt ptr idx) =
  cv_bvi_tmc_cb_to_bvi_worker (from_bvi_tmc_bvi_tmc_call_block v) (cv$Num loc_opt) (cv$Num ptr) (cv$Num idx) -/
theorem cv_bvi_tmc_cb_to_bvi_worker_thm (v : call_block) (loc_opt : Nat) (ptr : Nat) (idx : Nat) :
    from_bvi_bvi_exp (cb_to_bvi_worker v loc_opt ptr idx) =
      cv_bvi_tmc_cb_to_bvi_worker (from_bvi_tmc_bvi_tmc_call_block v) (cv.Num loc_opt) (cv.Num ptr) (cv.Num idx) := by replayed

/- HOL4: from_bvi_bvi_exp (cb_to_bvi_worker_aux cb loc_opt ptr idx) =
  cv_bvi_tmc_cb_to_bvi_worker_aux (from_bvi_tmc_bvi_tmc_call_block cb) (cv$Num loc_opt) (cv$Num ptr) (cv$Num idx) -/
theorem cv_bvi_tmc_cb_to_bvi_worker_aux_thm (cb : call_block) (loc_opt : Nat) (ptr : Nat) (idx : Nat) :
    from_bvi_bvi_exp (cb_to_bvi_worker_aux cb loc_opt ptr idx) =
      cv_bvi_tmc_cb_to_bvi_worker_aux (from_bvi_tmc_bvi_tmc_call_block cb) (cv.Num loc_opt) (cv.Num ptr) (cv.Num idx) := by replayed

/- HOL4: from_bvi_bvi_exp (cb_to_bvi_worker_aux_alt sh v loc_opt ptr idx) =
  cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv$Num sh) (from_bvi_tmc_bvi_tmc_call_block v) (cv$Num loc_opt) (cv$Num ptr)
    (cv$Num idx) -/
theorem cv_bvi_tmc_cb_to_bvi_worker_aux_alt_thm (sh : Nat) (v : call_block) (loc_opt : Nat) (ptr : Nat) (idx : Nat) :
    from_bvi_bvi_exp (cb_to_bvi_worker_aux_alt sh v loc_opt ptr idx) =
      cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv.Num sh) (from_bvi_tmc_bvi_tmc_call_block v) (cv.Num loc_opt) (cv.Num ptr)
        (cv.Num idx) := by replayed

/- HOL4:  [..]
from_option (from_pair (from_list f_a) from_bvi_tmc_bvi_tmc_call_block)
    (call_to_cb loc call_ts call_loc call_args call_h) =
  cv_bvi_tmc_call_to_cb (f_b loc) (cv$Num call_ts) (from_option f_b call_loc) (from_list f_a call_args)
    (from_option f_c call_h) -/
theorem cv_bvi_tmc_call_to_cb_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_b : β → cv) (t_b : cv → β) (f_c : γ → cv) (t_c : cv → γ) (f_a : α → cv) (loc : β) (call_ts : Nat) (call_loc : Option β) (call_args : List α) (call_h : Option γ) :
    from_to f_b t_b →
      from_to f_c t_c →
        from_option (from_pair (from_list f_a) from_bvi_tmc_bvi_tmc_call_block)
            (call_to_cb loc call_ts call_loc call_args call_h) =
          cv_bvi_tmc_call_to_cb (f_b loc) (cv.Num call_ts) (from_option f_b call_loc) (from_list f_a call_args)
            (from_option f_c call_h) := by replayed

/- HOL4: from_option (from_pair (from_list from_bvi_bvi_exp) from_bvi_tmc_bvi_tmc_call_block) (bvi_to_cb n loc v) =
  cv_bvi_tmc_bvi_to_cb (cv$Num n) (cv$Num loc) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tmc_bvi_to_cb_thm (n : Nat) (loc : Nat) (v : bvi.exp) :
    from_option (from_pair (from_list from_bvi_bvi_exp) from_bvi_tmc_bvi_tmc_call_block) (bvi_to_cb n loc v) =
      cv_bvi_tmc_bvi_to_cb (cv.Num n) (cv.Num loc) (from_bvi_bvi_exp v) := by replayed

/- HOL4: (bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v ⇒
   from_option (from_pair (from_list from_bvi_bvi_exp) (from_sum (from_list cv$Num) from_bvi_tmc_bvi_tmc_call_block))
     (bvi_to_cb_aux_sing n loc tag v) =
   cv_bvi_tmc_bvi_to_cb_aux_sing (cv$Num n) (cv$Num loc) (cv$Num tag) (from_bvi_bvi_exp v)) ∧
  (bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 v ⇒
   from_option (from_pair (from_list from_bvi_bvi_exp) (from_sum (from_list cv$Num) from_bvi_tmc_bvi_tmc_call_block))
     (bvi_to_cb_aux v2 v3 v4 v) =
   cv_bvi_tmc_bvi_to_cb_aux (cv$Num v2) (cv$Num v3) (cv$Num v4) (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_tmc_bvi_to_cb_aux_sing_thm (n : Nat) (loc : Nat) (tag : Nat) (v : bvi.exp) (v2 : Nat) (v3 : Nat) (v4 : Nat) :
    ∀ (v_1 : List bvi.exp),
      (bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v →
          from_option
              (from_pair (from_list from_bvi_bvi_exp) (from_sum (from_list cv.Num) from_bvi_tmc_bvi_tmc_call_block))
              (bvi_to_cb_aux_sing n loc tag v) =
            cv_bvi_tmc_bvi_to_cb_aux_sing (cv.Num n) (cv.Num loc) (cv.Num tag) (from_bvi_bvi_exp v)) ∧
        (bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 v_1 →
          from_option
              (from_pair (from_list from_bvi_bvi_exp) (from_sum (from_list cv.Num) from_bvi_tmc_bvi_tmc_call_block))
              (bvi_to_cb_aux v2 v3 v4 v_1) =
            cv_bvi_tmc_bvi_to_cb_aux (cv.Num v2) (cv.Num v3) (cv.Num v4) (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_pair (from_list cv$Num) cv$Num (bind n v) = cv_bvi_tmc_bind (cv$Num n) (from_list f_a v) -/
theorem cv_bvi_tmc_bind_thm {α : Type} [Nonempty α] (n : Nat) (v : List α) (f_a : α → cv) :
    from_pair (from_list cv.Num) cv.Num (bvi_tmc.bind n v) = cv_bvi_tmc_bind (cv.Num n) (from_list f_a v) := by replayed

/- HOL4: from_list from_bvi_tailrec_bvi_tailrec_v_ty (update_context ty ts x1 x2) =
  cv_bvi_tailrec_update_context (from_bvi_tailrec_bvi_tailrec_v_ty ty) (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts)
    (from_bvi_bvi_exp x1) (from_bvi_bvi_exp x2) -/
theorem cv_bvi_tailrec_update_context_thm (ty : v_ty) (ts : List v_ty) (x1 : bvi.exp) (x2 : bvi.exp) :
    from_list from_bvi_tailrec_bvi_tailrec_v_ty (update_context ty ts x1 x2) =
      cv_bvi_tailrec_update_context (from_bvi_tailrec_bvi_tailrec_v_ty ty)
        (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_bvi_exp x1) (from_bvi_bvi_exp x2) := by replayed

/- HOL4: from_list from_bvi_tailrec_bvi_tailrec_v_ty (try_update vty v ts) =
  cv_bvi_tailrec_try_update (from_bvi_tailrec_bvi_tailrec_v_ty vty) (from_option cv$Num v)
    (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) -/
theorem cv_bvi_tailrec_try_update_thm (vty : v_ty) (v : Option Nat) (ts : List v_ty) :
    from_list from_bvi_tailrec_bvi_tailrec_v_ty (try_update vty v ts) =
      cv_bvi_tailrec_try_update (from_bvi_tailrec_bvi_tailrec_v_ty vty) (from_option cv.Num v)
        (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) := by replayed

/- HOL4: from_bvi_bvi_exp (try_swap loc v exp) =
  cv_bvi_tailrec_try_swap (cv$Num loc) (from_bvi_tailrec_bvi_tailrec_assoc_op v) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_try_swap_thm (loc : Nat) (v : assoc_op) (exp : bvi.exp) :
    from_bvi_bvi_exp (try_swap loc v exp) =
      cv_bvi_tailrec_try_swap (cv.Num loc) (from_bvi_tailrec_bvi_tailrec_assoc_op v) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_closLang_closLang_op (to_op v) = cv_bvi_tailrec_to_op (from_bvi_tailrec_bvi_tailrec_assoc_op v) -/
theorem cv_bvi_tailrec_to_op_thm (v : assoc_op) :
    from_closLang_closLang_op (to_op v) = cv_bvi_tailrec_to_op (from_bvi_tailrec_bvi_tailrec_assoc_op v) := by replayed

/- HOL4: b2c (term_ok ts ty expr) =
  cv_bvi_tailrec_term_ok (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_tailrec_bvi_tailrec_v_ty ty)
    (from_bvi_bvi_exp expr) -/
theorem cv_bvi_tailrec_term_ok_thm (ts : List v_ty) (ty : v_ty) (expr : bvi.exp) :
    b2c (term_ok ts ty expr) =
      cv_bvi_tailrec_term_ok (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_tailrec_bvi_tailrec_v_ty ty)
        (from_bvi_bvi_exp expr) := by replayed

/- HOL4: bvi_tailrec_term_ok_int_pre ts expr ⇒
  b2c (term_ok_int ts expr) =
  cv_bvi_tailrec_term_ok_int (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_bvi_exp expr) -/
theorem cv_bvi_tailrec_term_ok_int_thm (ts : List v_ty) (expr : bvi.exp) :
    bvi_tailrec_term_ok_int_pre ts expr →
      b2c (term_ok_int ts expr) =
        cv_bvi_tailrec_term_ok_int (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_bvi_exp expr) := by replayed

/- HOL4: bvi_tailrec_term_ok_any_pre ts list v ⇒
  b2c (term_ok_any ts list v) =
  cv_bvi_tailrec_term_ok_any (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (b2c list) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_term_ok_any_thm (ts : List v_ty) (list : Prop) (v : bvi.exp) :
    bvi_tailrec_term_ok_any_pre ts list v →
      b2c (term_ok_any ts list v) =
        cv_bvi_tailrec_term_ok_any (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (b2c list) (from_bvi_bvi_exp v) := by replayed

/- HOL4: (bvi_tailrec_scan_expr_sing_pre ts loc v ⇒
   from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
     (from_pair from_bvi_tailrec_bvi_tailrec_v_ty (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op)))
     (scan_expr_sing ts loc v) =
   cv_bvi_tailrec_scan_expr_sing (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (cv$Num loc) (from_bvi_bvi_exp v)) ∧
  (bvi_tailrec_scan_expr_list_pre ts loc v ⇒
   from_list
     (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
        (from_pair from_bvi_tailrec_bvi_tailrec_v_ty (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op))))
     (scan_expr_list ts loc v) =
   cv_bvi_tailrec_scan_expr_list (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (cv$Num loc)
     (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_tailrec_scan_expr_sing_thm (ts : List v_ty) (loc : Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_tailrec_scan_expr_sing_pre ts loc v →
          from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
              (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
                (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op)))
              (scan_expr_sing ts loc v) =
            cv_bvi_tailrec_scan_expr_sing (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (cv.Num loc)
              (from_bvi_bvi_exp v)) ∧
        (bvi_tailrec_scan_expr_list_pre ts loc v_1 →
          from_list
              (from_pair (from_list from_bvi_tailrec_bvi_tailrec_v_ty)
                (from_pair from_bvi_tailrec_bvi_tailrec_v_ty
                  (from_pair b2c (from_option from_bvi_tailrec_bvi_tailrec_assoc_op))))
              (scan_expr_list ts loc v_1) =
            cv_bvi_tailrec_scan_expr_list (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (cv.Num loc)
              (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: bvi_tailrec_rewrite_pre loc next opr acc ts v ⇒
  from_pair b2c from_bvi_bvi_exp (rewrite loc next opr acc ts v) =
  cv_bvi_tailrec_rewrite (cv$Num loc) (cv$Num next) (from_bvi_tailrec_bvi_tailrec_assoc_op opr) (cv$Num acc)
    (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_rewrite_thm (loc : Nat) (next : Nat) (opr : assoc_op) (acc : Nat) (ts : List v_ty) (v : bvi.exp) :
    bvi_tailrec_rewrite_pre loc next opr acc ts v →
      from_pair b2c from_bvi_bvi_exp (rewrite loc next opr acc ts v) =
        cv_bvi_tailrec_rewrite (cv.Num loc) (cv.Num next) (from_bvi_tailrec_bvi_tailrec_assoc_op opr) (cv.Num acc)
          (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_bvi_exp (push_call n op acc exp v) =
  cv_bvi_tailrec_push_call (cv$Num n) (from_bvi_tailrec_bvi_tailrec_assoc_op op) (cv$Num acc) (from_bvi_bvi_exp exp)
    (from_option
       (from_pair cv$Num (from_pair f_a (from_pair (from_list from_bvi_bvi_exp) (from_option from_bvi_bvi_exp)))) v) -/
theorem cv_bvi_tailrec_push_call_thm {α : Type} [Nonempty α] (n : Nat) (op : assoc_op) (acc : Nat) (exp : bvi.exp) (v : Option (Nat × α × List bvi.exp × Option bvi.exp)) (f_a : α → cv) :
    from_bvi_bvi_exp (push_call n op acc exp v) =
      cv_bvi_tailrec_push_call (cv.Num n) (from_bvi_tailrec_bvi_tailrec_assoc_op op) (cv.Num acc) (from_bvi_bvi_exp exp)
        (from_option
          (from_pair cv.Num (from_pair f_a (from_pair (from_list from_bvi_bvi_exp) (from_option from_bvi_bvi_exp)))) v) := by replayed

/- HOL4: from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (opbinargs opr exp) =
  cv_bvi_tailrec_opbinargs (from_bvi_tailrec_bvi_tailrec_assoc_op opr) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_opbinargs_thm (opr : assoc_op) (exp : bvi.exp) :
    from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (opbinargs opr exp) =
      cv_bvi_tailrec_opbinargs (from_bvi_tailrec_bvi_tailrec_assoc_op opr) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_bvi_tailrec_bvi_tailrec_v_ty (op_type v) = cv_bvi_tailrec_op_type (from_bvi_tailrec_bvi_tailrec_assoc_op v) -/
theorem cv_bvi_tailrec_op_type_thm (v : assoc_op) :
    from_bvi_tailrec_bvi_tailrec_v_ty (op_type v) = cv_bvi_tailrec_op_type (from_bvi_tailrec_bvi_tailrec_assoc_op v) := by replayed

/- HOL4: b2c (op_eq v0 v) = cv_bvi_tailrec_op_eq (from_bvi_tailrec_bvi_tailrec_assoc_op v0) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_op_eq_thm (v0 : assoc_op) (v : bvi.exp) :
    b2c (op_eq v0 v) = cv_bvi_tailrec_op_eq (from_bvi_tailrec_bvi_tailrec_assoc_op v0) (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_bvi_exp (let_wrap arity id exp) =
  cv_bvi_tailrec_let_wrap (cv$Num arity) (from_bvi_bvi_exp id) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_let_wrap_thm (arity : Nat) (id : bvi.exp) (exp : bvi.exp) :
    from_bvi_bvi_exp (let_wrap arity id exp) =
      cv_bvi_tailrec_let_wrap (cv.Num arity) (from_bvi_bvi_exp id) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_option f_a (LAST1 v) = cv_bvi_tailrec_LAST1 (from_list f_a v) -/
theorem cv_bvi_tailrec_LAST1_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List α) :
    from_option f_a (LAST1 v) = cv_bvi_tailrec_LAST1 (from_list f_a v) := by replayed

/- HOL4: b2c (is_rel op) = cv_bvi_tailrec_is_rel (from_closLang_closLang_op op) -/
theorem cv_bvi_tailrec_is_rel_thm (op : closLang.op) :
    b2c (is_rel op) = cv_bvi_tailrec_is_rel (from_closLang_closLang_op op) := by replayed

/- HOL4: b2c (is_rec name v) = cv_bvi_tailrec_is_rec (cv$Num name) (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_is_rec_thm (name : Nat) (v : bvi.exp) :
    b2c (is_rec name v) = cv_bvi_tailrec_is_rec (cv.Num name) (from_bvi_bvi_exp v) := by replayed

/- HOL4: b2c (is_const v) = cv_bvi_tailrec_is_const (from_closLang_closLang_op v) -/
theorem cv_bvi_tailrec_is_const_thm (v : closLang.op) :
    b2c (is_const v) = cv_bvi_tailrec_is_const (from_closLang_closLang_op v) := by replayed

/- HOL4: b2c (is_arith op) = cv_bvi_tailrec_is_arith (from_closLang_closLang_op op) -/
theorem cv_bvi_tailrec_is_arith_thm (op : closLang.op) :
    b2c (is_arith op) = cv_bvi_tailrec_is_arith (from_closLang_closLang_op op) := by replayed

/- HOL4: from_option cv$Num (index_of v) = cv_bvi_tailrec_index_of (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_index_of_thm (v : bvi.exp) :
    from_option cv.Num (index_of v) = cv_bvi_tailrec_index_of (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_bvi_exp (id_from_op v) = cv_bvi_tailrec_id_from_op (from_bvi_tailrec_bvi_tailrec_assoc_op v) -/
theorem cv_bvi_tailrec_id_from_op_thm (v : assoc_op) :
    from_bvi_bvi_exp (id_from_op v) = cv_bvi_tailrec_id_from_op (from_bvi_tailrec_bvi_tailrec_assoc_op v) := by replayed

/- HOL4: (bvi_tailrec_has_rec_sing_pre loc v ⇒
   b2c (has_rec_sing loc v) = cv_bvi_tailrec_has_rec_sing (cv$Num loc) (from_bvi_bvi_exp v)) ∧
  (bvi_tailrec_has_rec_list_pre loc v ⇒
   b2c (has_rec_list loc v) = cv_bvi_tailrec_has_rec_list (cv$Num loc) (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_tailrec_has_rec_sing_thm (loc : Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_tailrec_has_rec_sing_pre loc v →
          b2c (has_rec_sing loc v) = cv_bvi_tailrec_has_rec_sing (cv.Num loc) (from_bvi_bvi_exp v)) ∧
        (bvi_tailrec_has_rec_list_pre loc v_1 →
          b2c (has_rec_list loc v_1) = cv_bvi_tailrec_has_rec_list (cv.Num loc) (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (get_bin_args op) =
  cv_bvi_tailrec_get_bin_args (from_bvi_bvi_exp op) -/
theorem cv_bvi_tailrec_get_bin_args_thm (op : bvi.exp) :
    from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (get_bin_args op) =
      cv_bvi_tailrec_get_bin_args (from_bvi_bvi_exp op) := by replayed

/- HOL4: from_bvi_tailrec_bvi_tailrec_assoc_op (from_op op) = cv_bvi_tailrec_from_op (from_closLang_closLang_op op) -/
theorem cv_bvi_tailrec_from_op_thm (op : closLang.op) :
    from_bvi_tailrec_bvi_tailrec_assoc_op (from_op op) = cv_bvi_tailrec_from_op (from_closLang_closLang_op op) := by replayed

/- HOL4: from_bvi_bvi_exp dummy = cv_bvi_tailrec_dummy (cv$Num 0) -/
theorem cv_bvi_tailrec_dummy_thm : from_bvi_bvi_exp dummy = cv_bvi_tailrec_dummy (cv.Num 0) := by replayed

/- HOL4: from_bvi_tailrec_bvi_tailrec_v_ty (decide_ty v0 v) =
  cv_bvi_tailrec_decide_ty (from_bvi_tailrec_bvi_tailrec_v_ty v0) (from_bvi_tailrec_bvi_tailrec_v_ty v) -/
theorem cv_bvi_tailrec_decide_ty_thm (v0 : v_ty) (v : v_ty) :
    from_bvi_tailrec_bvi_tailrec_v_ty (decide_ty v0 v) =
      cv_bvi_tailrec_decide_ty (from_bvi_tailrec_bvi_tailrec_v_ty v0) (from_bvi_tailrec_bvi_tailrec_v_ty v) := by replayed

/- HOL4: from_pair cv$Num
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
    (compile_prog do_it next xs) =
  cv_bvi_tailrec_compile_prog (b2c do_it) (cv$Num next)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))) xs) -/
theorem cv_bvi_tailrec_compile_prog_thm (do_it : Prop) (next : Nat) (xs : List (Nat × Nat × bvi.exp × metadata)) :
    from_pair cv.Num
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
        (bvi_tailrec.compile_prog do_it next xs) =
      cv_bvi_tailrec_compile_prog (b2c do_it) (cv.Num next)
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
          xs) := by replayed

/- HOL4: from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (compile_exp loc next arity exp) =
  cv_bvi_tailrec_compile_exp (cv$Num loc) (cv$Num next) (cv$Num arity) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_compile_exp_thm (loc : Nat) (next : Nat) (arity : Nat) (exp : bvi.exp) :
    from_option (from_pair from_bvi_bvi_exp from_bvi_bvi_exp) (bvi_tailrec.compile_exp loc next arity exp) =
      cv_bvi_tailrec_compile_exp (cv.Num loc) (cv.Num next) (cv.Num arity) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: bvi_tailrec_compile_each_pre next v ⇒
  from_pair cv$Num
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
    (compile_each next v) =
  cv_bvi_tailrec_compile_each (cv$Num next)
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))) v) -/
theorem cv_bvi_tailrec_compile_each_thm (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)) :
    bvi_tailrec_compile_each_pre next v →
      from_pair cv.Num
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
          (bvi_tailrec.compile_each next v) =
        cv_bvi_tailrec_compile_each (cv.Num next)
          (from_list
            (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
            v) := by replayed

/- HOL4: from_option from_bvi_bvi_exp (check_op ts opr loc exp) =
  cv_bvi_tailrec_check_op (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_tailrec_bvi_tailrec_assoc_op opr)
    (cv$Num loc) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_check_op_thm (ts : List v_ty) (opr : assoc_op) (loc : Nat) (exp : bvi.exp) :
    from_option from_bvi_bvi_exp (check_op ts opr loc exp) =
      cv_bvi_tailrec_check_op (from_list from_bvi_tailrec_bvi_tailrec_v_ty ts) (from_bvi_tailrec_bvi_tailrec_assoc_op opr)
        (cv.Num loc) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_option from_bvi_tailrec_bvi_tailrec_assoc_op (check_exp loc arity exp) =
  cv_bvi_tailrec_check_exp (cv$Num loc) (cv$Num arity) (from_bvi_bvi_exp exp) -/
theorem cv_bvi_tailrec_check_exp_thm (loc : Nat) (arity : Nat) (exp : bvi.exp) :
    from_option from_bvi_tailrec_bvi_tailrec_assoc_op (check_exp loc arity exp) =
      cv_bvi_tailrec_check_exp (cv.Num loc) (cv.Num arity) (from_bvi_bvi_exp exp) := by replayed

/- HOL4: from_option
    (from_pair cv$Num (from_pair cv$Num (from_pair (from_list from_bvi_bvi_exp) (from_option from_bvi_bvi_exp))))
    (args_from v) = cv_bvi_tailrec_args_from (from_bvi_bvi_exp v) -/
theorem cv_bvi_tailrec_args_from_thm (v : bvi.exp) :
    from_option
        (from_pair cv.Num (from_pair cv.Num (from_pair (from_list from_bvi_bvi_exp) (from_option from_bvi_bvi_exp))))
        (args_from v) =
      cv_bvi_tailrec_args_from (from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_tailrec_bvi_tailrec_v_ty (arg_ty v) = cv_bvi_tailrec_arg_ty (from_closLang_closLang_op v) -/
theorem cv_bvi_tailrec_arg_ty_thm (v : closLang.op) :
    from_bvi_tailrec_bvi_tailrec_v_ty (arg_ty v) = cv_bvi_tailrec_arg_ty (from_closLang_closLang_op v) := by replayed

/- HOL4: from_bvi_bvi_exp (apply_op op e1 e2) =
  cv_bvi_tailrec_apply_op (from_bvi_tailrec_bvi_tailrec_assoc_op op) (from_bvi_bvi_exp e1) (from_bvi_bvi_exp e2) -/
theorem cv_bvi_tailrec_apply_op_thm (op : assoc_op) (e1 : bvi.exp) (e2 : bvi.exp) :
    from_bvi_bvi_exp (apply_op op e1 e2) =
      cv_bvi_tailrec_apply_op (from_bvi_tailrec_bvi_tailrec_assoc_op op) (from_bvi_bvi_exp e1) (from_bvi_bvi_exp e2) := by replayed

/- HOL4: cv$Num (extract v ys) = cv_bvi_let_extract (from_bvi_bvi_exp v) (from_list f_a ys) -/
theorem cv_bvi_let_extract_thm {α : Type} [Nonempty α] (v : bvi.exp) (ys : List α) (f_a : α → cv) :
    cv.Num (bvi_let.extract v ys) = cv_bvi_let_extract (from_bvi_bvi_exp v) (from_list f_a ys) := by replayed

/- HOL4: from_list cv$Num (extract_list v) = cv_bvi_let_extract_list (from_list from_bvi_bvi_exp v) -/
theorem cv_bvi_let_extract_list_thm (v : List bvi.exp) :
    from_list cv.Num (bvi_let.extract_list v) = cv_bvi_let_extract_list (from_list from_bvi_bvi_exp v) := by replayed

/- HOL4: from_bvi_bvi_exp (delete_var v) = cv_bvi_let_delete_var (from_bvi_bvi_exp v) -/
theorem cv_bvi_let_delete_var_thm (v : bvi.exp) :
    from_bvi_bvi_exp (bvi_let.delete_var v) = cv_bvi_let_delete_var (from_bvi_bvi_exp v) := by replayed

/- HOL4: (bvi_let_compile_sing_pre env d v ⇒
   from_bvi_bvi_exp (compile_sing env d v) =
   cv_bvi_let_compile_sing (from_list cv$Num env) (cv$Num d) (from_bvi_bvi_exp v)) ∧
  (bvi_let_compile_list_pre env d v ⇒
   from_list from_bvi_bvi_exp (compile_list env d v) =
   cv_bvi_let_compile_list (from_list cv$Num env) (cv$Num d) (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_let_compile_sing_thm (env : List Nat) (d : Nat) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_let_compile_sing_pre env d v →
          from_bvi_bvi_exp (bvi_let.compile_sing env d v) =
            cv_bvi_let_compile_sing (from_list cv.Num env) (cv.Num d) (from_bvi_bvi_exp v)) ∧
        (bvi_let_compile_list_pre env d v_1 →
          from_list from_bvi_bvi_exp (bvi_let.compile_list env d v_1) =
            cv_bvi_let_compile_list (from_list cv.Num env) (cv.Num d) (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_bvi_bvi_exp (compile_exp x) = cv_bvi_let_compile_exp (from_bvi_bvi_exp x) -/
theorem cv_bvi_let_compile_exp_thm (x : bvi.exp) :
    from_bvi_bvi_exp (bvi_let.compile_exp x) = cv_bvi_let_compile_exp (from_bvi_bvi_exp x) := by replayed

/- HOL4: b2c (wrapper_ok name arity body) = cv_bvi_inline_wrapper_ok (cv$Num name) (cv$Num arity) (from_bvi_bvi_exp body) -/
theorem cv_bvi_inline_wrapper_ok_thm (name : Nat) (arity : Nat) (body : bvi.exp) :
    b2c (wrapper_ok name arity body) = cv_bvi_inline_wrapper_ok (cv.Num name) (cv.Num arity) (from_bvi_bvi_exp body) := by replayed

/- HOL4: (bvi_inline_remove_ticks_exp_pre v ⇒
   from_bvi_bvi_exp (remove_ticks_exp v) = cv_bvi_inline_remove_ticks_exp (from_bvi_bvi_exp v)) ∧
  (bvi_inline_remove_ticks_exps_pre v ⇒
   from_list from_bvi_bvi_exp (remove_ticks_exps v) = cv_bvi_inline_remove_ticks_exps (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_inline_remove_ticks_exp_thm (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_inline_remove_ticks_exp_pre v →
          from_bvi_bvi_exp (bvi_inline.remove_ticks_exp v) = cv_bvi_inline_remove_ticks_exp (from_bvi_bvi_exp v)) ∧
        (bvi_inline_remove_ticks_exps_pre v_1 →
          from_list from_bvi_bvi_exp (bvi_inline.remove_ticks_exps v_1) =
            cv_bvi_inline_remove_ticks_exps (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: (bvi_inline_inline_exp_pre cs v ⇒
   from_bvi_bvi_exp (inline_exp cs v) =
   cv_bvi_inline_inline_exp (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) cs) (from_bvi_bvi_exp v)) ∧
  (bvi_inline_inline_exps_pre cs v ⇒
   from_list from_bvi_bvi_exp (inline_exps cs v) =
   cv_bvi_inline_inline_exps (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) cs)
     (from_list from_bvi_bvi_exp v)) -/
theorem cv_bvi_inline_inline_exp_thm (cs : spt (Nat × bvi.exp)) (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      (bvi_inline_inline_exp_pre cs v →
          from_bvi_bvi_exp (inline_exp cs v) =
            cv_bvi_inline_inline_exp (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) cs)
              (from_bvi_bvi_exp v)) ∧
        (bvi_inline_inline_exps_pre cs v_1 →
          from_list from_bvi_bvi_exp (inline_exps cs v_1) =
            cv_bvi_inline_inline_exps (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) cs)
              (from_list from_bvi_bvi_exp v_1)) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))) (inline_all cs v) =
  cv_bvi_inline_inline_all (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) cs)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) v) -/
theorem cv_bvi_inline_inline_all_thm {α : Type} [Nonempty α] (f_a : α → cv) (cs : spt (Nat × bvi.exp)) (v : List (Nat × Nat × bvi.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a)))) (inline_all cs v) =
      cv_bvi_inline_inline_all (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) cs)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) v) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))) (compile_prog prog) =
  cv_bvi_inline_compile_prog (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) prog) -/
theorem cv_bvi_inline_compile_prog_thm {α : Type} [Nonempty α] (f_a : α → cv) (prog : List (Nat × Nat × bvi.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))))
        (bvi_inline.compile_prog prog) =
      cv_bvi_inline_compile_prog (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) prog) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp))
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a)))) (compile_inc cs prog) =
  cv_bvi_inline_compile_inc (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) cs)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp f_a))) prog) -/
theorem cv_bvi_inline_compile_inc_thm {α : Type} [Nonempty α] (f_a : α → cv) (cs : spt (Nat × bvi.exp)) (prog : List (Nat × Nat × bvi.exp × α)) :
    from_pair (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp))
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))))
        (bvi_inline.compile_inc cs prog) =
      cv_bvi_inline_compile_inc (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) cs)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp f_a))) prog) := by replayed

/- HOL4: b2c (canonical_wrapper name arity v) =
  cv_bvi_inline_canonical_wrapper (cv$Num name) (cv$Num arity) (from_bvi_bvi_exp v) -/
theorem cv_bvi_inline_canonical_wrapper_thm (name : Nat) (arity : Nat) (v : bvi.exp) :
    b2c (canonical_wrapper name arity v) =
      cv_bvi_inline_canonical_wrapper (cv.Num name) (cv.Num arity) (from_bvi_bvi_exp v) := by replayed

/- HOL4: bvi_inline_bvi_mk_tick_pre n e ⇒
  from_bvi_bvi_exp (bvi_mk_tick n e) = cv_bvi_inline_bvi_mk_tick (cv$Num n) (from_bvi_bvi_exp e) -/
theorem cv_bvi_inline_bvi_mk_tick_thm (n : Nat) (e : bvi.exp) :
    bvi_inline_bvi_mk_tick_pre n e →
      from_bvi_bvi_exp (bvi_mk_tick n e) = cv_bvi_inline_bvi_mk_tick (cv.Num n) (from_bvi_bvi_exp e) := by replayed

/- HOL4: cv$Num bool_id = cv$Num 0 -/
theorem cv_bool_id_thm : cv.Num bool_id = cv.Num 0 := by replayed

/- HOL4: cv$Num bind_tag = cv$Num 0 -/
theorem cv_bind_tag_thm : cv.Num bind_tag = cv.Num 0 := by replayed

/- HOL4: from_pair from_backend_backend_config (from_list from_flatLang_flatLang_exp) (to_flat c p) =
  cv_backend_to_flat (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_to_flat_thm (c : backend.config) (p : List dec) :
    from_pair from_backend_backend_config (from_list from_flatLang_flatLang_exp) (to_flat c p) =
      cv_backend_to_flat (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair from_backend_backend_config
    (from_list
       (from_pair cv$Num
          (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))))
    (to_data c p) = cv_backend_to_data (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_to_data_thm (c : backend.config) (p : List dec) :
    from_pair from_backend_backend_config
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))))
        (to_data c p) =
      cv_backend_to_data (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair from_backend_backend_config (from_list from_closLang_closLang_exp) (to_clos c p) =
  cv_backend_to_clos (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_to_clos_thm (c : backend.config) (p : List dec) :
    from_pair from_backend_backend_config (from_list from_closLang_closLang_exp) (to_clos c p) =
      cv_backend_to_clos (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair from_backend_backend_config
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata))))
    (to_bvl c p) = cv_backend_to_bvl (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_to_bvl_thm (c : backend.config) (p : List dec) :
    from_pair from_backend_backend_config
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata))))
        (to_bvl c p) =
      cv_backend_to_bvl (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair from_backend_backend_config
    (from_list
       (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
    (to_bvi c p) = cv_backend_to_bvi (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_to_bvi_thm (c : backend.config) (p : List dec) :
    from_pair from_backend_backend_config
        (from_list
          (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))))
        (to_bvi c p) =
      cv_backend_to_bvi (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_source_to_flat_source_to_flat_config v.source_conf =
  cv_backend_recordtype.config.seldef.source_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_source_conf_thm (v : backend.config) :
    from_source_to_flat_source_to_flat_config (backend.config.source_conf v) =
      cv_backend_recordtype.config.seldef.source_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_clos_to_bvl_clos_to_bvl_config v.clos_conf =
  cv_backend_recordtype.config.seldef.clos_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_clos_conf_thm (v : backend.config) :
    from_clos_to_bvl_clos_to_bvl_config (backend.config.clos_conf v) =
      cv_backend_recordtype.config.seldef.clos_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_bvl_to_bvi_bvl_to_bvi_config v.bvl_conf =
  cv_backend_recordtype.config.seldef.bvl_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_bvl_conf_thm (v : backend.config) :
    from_bvl_to_bvi_bvl_to_bvi_config (backend.config.bvl_conf v) =
      cv_backend_recordtype.config.seldef.bvl_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
    (from_pair from_backend_backend_config (from_list from_flatLang_flatLang_exp)) (to_flat_all c p) =
  cv_backend_passes_to_flat_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_passes_to_flat_all_thm (c : backend.config) (p : List dec) :
    from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
        (from_pair from_backend_backend_config (from_list from_flatLang_flatLang_exp)) (to_flat_all c p) =
      cv_backend_passes_to_flat_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
    (from_pair from_backend_backend_config
       (from_list
          (from_pair cv$Num
             (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))))
    (to_data_all c p) = cv_backend_passes_to_data_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_passes_to_data_all_thm (c : backend.config) (p : List dec) :
    from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
        (from_pair from_backend_backend_config
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))))
        (to_data_all c p) =
      cv_backend_passes_to_data_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
    (from_pair from_backend_backend_config (from_list from_closLang_closLang_exp)) (to_clos_all c p) =
  cv_backend_passes_to_clos_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_passes_to_clos_all_thm (c : backend.config) (p : List dec) :
    from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
        (from_pair from_backend_backend_config (from_list from_closLang_closLang_exp)) (to_clos_all c p) =
      cv_backend_passes_to_clos_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
    (from_pair from_backend_backend_config
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))))
    (to_bvl_all c p) = cv_backend_passes_to_bvl_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_passes_to_bvl_all_thm (c : backend.config) (p : List dec) :
    from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
        (from_pair from_backend_backend_config
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))))
        (to_bvl_all c p) =
      cv_backend_passes_to_bvl_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
    (from_pair from_backend_backend_config
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))))
    (to_bvi_all c p) = cv_backend_passes_to_bvi_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) -/
theorem cv_backend_passes_to_bvi_all_thm (c : backend.config) (p : List dec) :
    from_pair (from_list (from_pair from_mlstring_mlstring_mlstring from_backend_passes_backend_passes_any_prog))
        (from_pair from_backend_backend_config
          (from_list
            (from_pair cv.Num
              (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))))
        (to_bvi_all c p) =
      cv_backend_passes_to_bvi_all (from_backend_backend_config c) (from_list from_ast_ast_dec p) := by replayed

/- HOL4: b2c (small_enough_int i) = cv_backend_common_small_enough_int (from_int i) -/
theorem cv_backend_common_small_enough_int_thm (i : Int) :
    b2c (small_enough_int i) = cv_backend_common_small_enough_int (from_int i) := by replayed

/- HOL4: cv$Num (runtime_exn_tag tag) = cv_backend_common_runtime_exn_tag (cv$Num tag) -/
theorem cv_backend_common_runtime_exn_tag_thm (tag : Nat) :
    cv.Num (runtime_exn_tag tag) = cv_backend_common_runtime_exn_tag (cv.Num tag) := by replayed

/- HOL4: cv$Num (runtime_ctor_tag tag) = cv_backend_common_runtime_ctor_tag (cv$Num tag) -/
theorem cv_backend_common_runtime_ctor_tag_thm (tag : Nat) :
    cv.Num (runtime_ctor_tag tag) = cv_backend_common_runtime_ctor_tag (cv.Num tag) := by replayed

/- HOL4: from_backend_common_backend_common_tra orphan_trace = cv_backend_common_orphan_trace (cv$Num 0) -/
theorem cv_backend_common_orphan_trace_thm :
    from_backend_common_backend_common_tra orphan_trace = cv_backend_common_orphan_trace (cv.Num 0) := by replayed

/- HOL4: from_backend_common_backend_common_tra (tr § n) =
  cv_backend_common_mk_cons (from_backend_common_backend_common_tra tr) (cv$Num n) -/
theorem cv_backend_common_mk_cons_thm (tr : tra) (n : Nat) :
    from_backend_common_backend_common_tra (mk_cons tr n) =
      cv_backend_common_mk_cons (from_backend_common_backend_common_tra tr) (cv.Num n) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (list_delete v s) =
  cv_backend_common_list_delete (from_list cv$Num v) (from_sptree_sptree_spt f_a s) -/
theorem cv_backend_common_list_delete_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List Nat) (s : spt α) :
    from_sptree_sptree_spt f_a (list_delete v s) =
      cv_backend_common_list_delete (from_list cv.Num v) (from_sptree_sptree_spt f_a s) := by replayed

/- HOL4: b2c (is_exn_tag tag) = cv_backend_common_is_exn_tag (cv$Num tag) -/
theorem cv_backend_common_is_exn_tag_thm (tag : Nat) :
    b2c (is_exn_tag tag) = cv_backend_common_is_exn_tag (cv.Num tag) := by replayed

/- HOL4: from_backend_common_backend_common_metadata empty_metadata = cv_backend_common_empty_metadata (cv$Num 0) -/
theorem cv_backend_common_empty_metadata_thm :
    from_backend_common_backend_common_metadata empty_metadata = cv_backend_common_empty_metadata (cv.Num 0) := by replayed

/- HOL4: cv$Num (clos_tag_shift tag) = cv_backend_common_clos_tag_shift (cv$Num tag) -/
theorem cv_backend_common_clos_tag_shift_thm (tag : Nat) :
    cv.Num (clos_tag_shift tag) = cv_backend_common_clos_tag_shift (cv.Num tag) := by replayed

/- HOL4: cv$Num (bool_to_tag b) = cv_backend_common_bool_to_tag (b2c b) -/
theorem cv_backend_common_bool_to_tag_thm (b : Prop) :
    cv.Num (bool_to_tag b) = cv_backend_common_bool_to_tag (b2c b) := by replayed

/- HOL4: from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d))) (add_metadata md xs) =
  cv_backend_common_add_metadata (f_d md) (from_list (from_pair f_a (from_pair f_b f_c)) xs) -/
theorem cv_backend_common_add_metadata_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) (f_d : δ → cv) (md : δ) (xs : List (α × β × γ)) :
    from_list (from_pair f_a (from_pair f_b (from_pair f_c f_d))) (add_metadata md xs) =
      cv_backend_common_add_metadata (f_d md) (from_list (from_pair f_a (from_pair f_b f_c)) xs) := by replayed

/- HOL4: from_backend_common_backend_common_metadata (add_annotation a v) =
  cv_backend_common_add_annotation (from_backend_common_backend_common_annotation a)
    (from_backend_common_backend_common_metadata v) -/
theorem cv_backend_common_add_annotation_thm (a : annotation) (v : metadata) :
    from_backend_common_backend_common_metadata (add_annotation a v) =
      cv_backend_common_add_annotation (from_backend_common_backend_common_annotation a)
        (from_backend_common_backend_common_metadata v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (pat_bindings v) = cv_ast_pat_bindings (from_ast_ast_pat v) ∧
  from_list from_mlstring_mlstring_mlstring (pats_bindings v) = cv_ast_pats_bindings (from_list from_ast_ast_pat v) -/
theorem cv_ast_pat_bindings_thm (v : ast.pat) :
    ∀ (v_1 : List ast.pat),
      from_list from_mlstring_mlstring_mlstring (ast.pat_bindings v) = cv_ast_pat_bindings (from_ast_ast_pat v) ∧
        from_list from_mlstring_mlstring_mlstring (ast.pats_bindings v_1) =
          cv_ast_pats_bindings (from_list from_ast_ast_pat v_1) := by replayed

/- HOL4: cv$Num (lit_size v) = cv_ast_lit_size (from_ast_ast_lit v) -/
theorem cv_ast_lit_size_thm (v : ast.lit) : cv.Num (lit_size v) = cv_ast_lit_size (from_ast_ast_lit v) := by replayed

/- HOL4: from_closLang_closLang_exp (arg2_lam_lam_Op_MemOp_Update_C y_t x_xs) =
  cv_arg2_lam_lam_Op_MemOp_Update_C (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem cv_arg2_lam_lam_Op_MemOp_Update_C_thm (y_t : tra) (x_xs : List closLang.exp) :
    from_closLang_closLang_exp (arg2_lam_lam_Op_MemOp_Update_C y_t x_xs) =
      cv_arg2_lam_lam_Op_MemOp_Update_C (from_backend_common_backend_common_tra y_t)
        (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: from_closLang_closLang_exp (arg2_lam_lam_App_NONE_CONS_NIL y_t x_xs) =
  cv_arg2_lam_lam_App_NONE_CONS_NIL (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem cv_arg2_lam_lam_App_NONE_CONS_NIL_thm (y_t : tra) (x_xs : List closLang.exp) :
    from_closLang_closLang_exp (arg2_lam_lam_App_NONE_CONS_NIL y_t x_xs) =
      cv_arg2_lam_lam_App_NONE_CONS_NIL (from_backend_common_backend_common_tra y_t)
        (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: from_closLang_closLang_exp (arg1_lam x_xs) = cv_arg1_lam (from_list from_closLang_closLang_exp x_xs) -/
theorem cv_arg1_lam_thm (x_xs : List closLang.exp) :
    from_closLang_closLang_exp (arg1_lam x_xs) = cv_arg1_lam (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: from_closLang_closLang_exp (arg1_lam_Op_MemOp_El_CONS_Op_N y_v0 y_t x_xs) =
  cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv$Num y_v0) (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem cv_arg1_lam_Op_MemOp_El_CONS_Op_N_thm (y_v0 : Nat) (y_t : tra) (x_xs : List closLang.exp) :
    from_closLang_closLang_exp (arg1_lam_Op_MemOp_El_CONS_Op_N y_v0 y_t x_xs) =
      cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv.Num y_v0) (from_backend_common_backend_common_tra y_t)
        (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: cv$Num AllocGlobal_location = cv$Num 68 -/
theorem cv_AllocGlobal_location_thm : cv.Num AllocGlobal_location = cv.Num 68 := by replayed

/- HOL4: T ⇒
  from_closLang_closLang_exp (compile_unsafe_index x_t (λv2. compile_smallnum_arith y_t y_v0 v2) x_xs) =
  cv_compile_unsafe_index_lam_compi (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_arith y_v0)
    (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) -/
theorem compile_unsafe_index_lam_compi_ho (x_t : tra) (y_t : tra) (y_v0 : ast.arith) (x_xs : List closLang.exp) :
    True →
      from_closLang_closLang_exp (compile_unsafe_index x_t (fun v2 => compile_smallnum_arith y_t y_v0 v2) x_xs) =
        cv_compile_unsafe_index_lam_compi (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_arith y_v0)
          (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) := by replayed

/- HOL4: T ⇒
  from_closLang_closLang_exp (compile_unsafe_index x_t (λv2. compile_smallnum_test y_t y_v0 v2) x_xs) =
  cv_compile_unsafe_index_lam_compi_2 (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_test y_v0)
    (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) -/
theorem compile_unsafe_index_lam_compi_2_ho (x_t : tra) (y_t : tra) (y_v0 : test) (x_xs : List closLang.exp) :
    True →
      from_closLang_closLang_exp (compile_unsafe_index x_t (fun v2 => compile_smallnum_test y_t y_v0 v2) x_xs) =
        cv_compile_unsafe_index_lam_compi_2 (from_list from_closLang_closLang_exp x_xs) (from_ast_ast_test y_v0)
          (from_backend_common_backend_common_tra y_t) (from_backend_common_backend_common_tra x_t) := by replayed

/- HOL4: T ⇒
  from_closLang_closLang_exp (arg2 x_xs (λv1 v2. Op y_t (MemOp Update) [v1; Op None (IntOp (Const 0)) []; v2])) =
  cv_arg2_lam_lam_Op_MemOp_Update_C (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem arg2_lam_lam_Op_MemOp_Update_C_ho (x_xs : List closLang.exp) (y_t : tra) :
    True →
      from_closLang_closLang_exp
          (arg2 x_xs fun v1 v2 =>
            closLang.Op y_t (MemOp Update) [v1, closLang.Op None (IntOp (Const (int_of_num 0))) [], v2]) =
        cv_arg2_lam_lam_Op_MemOp_Update_C (from_backend_common_backend_common_tra y_t)
          (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: T ⇒
  from_closLang_closLang_exp (arg2 x_xs (λv1 v2. App y_t NONE v2 [v1])) =
  cv_arg2_lam_lam_App_NONE_CONS_NIL (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem arg2_lam_lam_App_NONE_CONS_NIL_ho (x_xs : List closLang.exp) (y_t : tra) :
    True →
      from_closLang_closLang_exp (arg2 x_xs fun v1 v2 => closLang.App y_t none v2 [v1]) =
        cv_arg2_lam_lam_App_NONE_CONS_NIL (from_backend_common_backend_common_tra y_t)
          (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: T ⇒
  from_closLang_closLang_exp (arg1 x_xs (λv1. Op y_t (MemOp El) [Op None (IntOp (Const (&y_v0))) []; v1])) =
  cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv$Num y_v0) (from_backend_common_backend_common_tra y_t)
    (from_list from_closLang_closLang_exp x_xs) -/
theorem arg1_lam_Op_MemOp_El_CONS_Op_N_ho (x_xs : List closLang.exp) (y_t : tra) (y_v0 : Nat) :
    True →
      from_closLang_closLang_exp
          (arg1 x_xs fun v1 =>
            closLang.Op y_t (MemOp closLang.El) [closLang.Op None (IntOp (Const (int_of_num y_v0))) [], v1]) =
        cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv.Num y_v0) (from_backend_common_backend_common_tra y_t)
          (from_list from_closLang_closLang_exp x_xs) := by replayed

/- HOL4: T ⇒ from_closLang_closLang_exp (arg1 x_xs (λv4. v4)) = cv_arg1_lam (from_list from_closLang_closLang_exp x_xs) -/
theorem arg1_lam_ho (x_xs : List closLang.exp) :
    True → from_closLang_closLang_exp (arg1 x_xs fun v4 => v4) = cv_arg1_lam (from_list from_closLang_closLang_exp x_xs) := by replayed

end to_data_cv
