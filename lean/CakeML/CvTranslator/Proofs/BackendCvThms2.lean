import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.CvCompute.BackendAsm
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Export
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.LabFilter
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.RegAlloc.Parmove
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Compiler.Backend.Serialiser.NumListEncDec
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.StackNames
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.WordUnreach
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.CvStd
import CakeML.CvTranslator.Generated.BackendCv1
import CakeML.CvTranslator.Generated.BackendCv2
import CakeML.CvTranslator.Generated.BackendCv3
import CakeML.CvTranslator.Generated.BackendCv4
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
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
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
import CakeML.Semantics.FpSem
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.EvaluateDec
import CakeML.Translator.MlProg
import CakeML.CvTranslator.Generated.BackendX64EvalCv
import CakeML.Replay.BackendCvProofs2
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with cv_trans. The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace backend_cv
open HOL
open asm (arch_bytes arch_shift arch_width arch_width_bits asm binop cmp fp inst int_offset_ok memop offset_ok reg_imm)
open ast (ast_t dec div_round opb pat prim_type shift test thunk_mode thunk_op word_size)
open backend (ffinames_to_string_list set_oracle)
open backend_asm (attach_bitmaps)
open backend_common (opw smallnum_op tra)
open backend_enc_dec (asm_arch_width_enc asm_arch_width_enc' ast_arith_enc' ast_div_round_enc' ast_lit_enc' ast_op_enc' ast_opb_enc' ast_prim_type_enc' ast_shift_enc' ast_test_enc' ast_thunk_mode_enc' ast_thunk_op_enc' ast_word_size_enc' backend_common_opw_enc' backend_common_smallnum_op_enc' backend_common_tra_enc' backend_config_enc bvi_exp_enc bvl_exp_enc bvl_to_bvi_config_enc closLang_block_op_enc' closLang_const_part_enc' closLang_exp_enc closLang_glob_op_enc' closLang_int_op_enc' closLang_mem_op_enc' closLang_op_enc' closLang_word_op_enc' clos_known_config_enc clos_known_val_approx_enc clos_to_bvl_config_enc data_to_word_config_enc data_to_word_gc_kind_enc data_to_word_gc_kind_enc' encode_backend_config ffi_ffiname_enc ffi_ffiname_enc' ffi_shmem_op_enc' flat_pattern_config_enc fpSem_fp_bop_enc' fpSem_fp_cmp_enc' fpSem_fp_top_enc' fpSem_fp_uop_enc' lab_to_target_config_enc lab_to_target_shmem_info_num_enc mlstring_enc' presLang_tap_config_enc presLang_tap_config_enc' source_to_flat_config_enc source_to_flat_environment_enc source_to_flat_environment_store_enc source_to_flat_glob_info_enc' source_to_flat_next_indices_enc source_to_flat_var_name_enc source_to_flat_var_name_enc' stack_to_lab_config_enc word8_enc' word_to_stack_config_enc word_to_word_config_enc)
open balanced_map (balanceL balanceR balanced_map empty size)
open basis_cv (from_misc_misc_app_list from_mlstring_mlstring_mlstring)
open closLang (block_op const const_part glob_op int_op mem_op word_op)
open clos_known (val_approx)
open cv_std (list_mapi)
open data_to_word (adjust_set adjust_sets adjust_var fp_bop_inst fp_cmp_inst fp_top_inst fp_uop_inst gc_kind get_gen_size get_names lookup_word_op shift_length small_shift_length word_op_type)
open evaluate_dec (check_cons_dec check_cons_dec_list)
open ffi (ffiname shmem_op)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open labLang (asm_with_lab lab line sec)
open lab_filter (filter_skip not_skip)
open lab_to_target (add_nop compute_labels_alt ffi_offset find_ffi_names find_pos get_ffi_index get_jump_offset get_label get_memop_info get_shmem_info get_zero_labs_acc lab_inst line_bytes line_get_zero_labs_acc lines_upd_lab_len list_add_if_fresh pad_bytes pad_code pad_section prog_to_bytes sec_get_zero_labs_acc section_labels shmem_info_num upd_lab_len zero_labs_acc_exist zero_labs_acc_of)
open misc (anub app_list find_index the)
open ml_prog (prog_syntax_ok)
open mlstring (implode mlstring)
open num_list_enc_dec (append_rev bool_enc char_enc int_enc list_enc mlstring_enc namespace_depth namespace_depth_list num_enc num_to_chars option_enc prod_enc rev_nums_to_chars spt_depth spt_enc' spt_enc'' sum_enc unit_enc word_enc)
open num_tree_enc_dec (bool_enc' chr_enc' int_enc' list_enc' num_enc' num_tree num_tree_enc num_tree_enc' option_enc' word64_enc')
open parmove (fstep parmove pmov)
open presLang (tap_config)
open reg_alloc (clash_tree is_alloc_var is_phy_var numset_list_delete)
open semanticPrimitives (TypeStamp build_constrs build_tdefs do_con_check stamp)
open source_cv (from_ast_ast_arith from_ast_ast_ast_t from_ast_ast_dec from_ast_ast_div_round from_ast_ast_exp from_ast_ast_lit from_ast_ast_op from_ast_ast_opb from_ast_ast_pat from_ast_ast_prim_type from_ast_ast_shift from_ast_ast_test from_ast_ast_thunk_mode from_ast_ast_thunk_op from_ast_ast_word_size from_namespace_namespace_id from_namespace_namespace_namespace)
open source_to_flat (environment environment_store glob_info next_indices var_name)
open sptree (inter_eq lookup mapi mapi0 toAList wf)
open stackLang (store_name)
open stack_names (dest_find_name)
open stack_remove (store_length store_list store_pos stub_names)
open stack_to_lab (find_lab is_gen_gc negate)
open to_data_cv (from_asm_asm_arch_width from_asm_asm_arith from_asm_asm_asm from_asm_asm_binop from_asm_asm_cmp from_asm_asm_fp from_asm_asm_inst from_asm_asm_memop from_asm_asm_reg_imm from_backend_backend_config from_backend_common_backend_common_opw from_backend_common_backend_common_smallnum_op from_backend_common_backend_common_tra from_bvi_bvi_exp from_bvl_bvl_exp from_bvl_to_bvi_bvl_to_bvi_config from_closLang_closLang_block_op from_closLang_closLang_const from_closLang_closLang_const_part from_closLang_closLang_exp from_closLang_closLang_glob_op from_closLang_closLang_int_op from_closLang_closLang_mem_op from_closLang_closLang_op from_closLang_closLang_word_op from_clos_known_clos_known_config from_clos_known_clos_known_val_approx from_clos_to_bvl_clos_to_bvl_config from_data_to_word_data_to_word_config from_data_to_word_data_to_word_gc_kind from_ffi_ffi_ffiname from_ffi_ffi_shmem_op from_flat_pattern_flat_pattern_config from_fpSem_fpSem_fp_bop from_fpSem_fpSem_fp_cmp from_fpSem_fpSem_fp_top from_fpSem_fpSem_fp_uop from_labLang_labLang_asm_with_lab from_labLang_labLang_lab from_labLang_labLang_line from_labLang_labLang_sec from_lab_to_target_lab_to_target_config from_lab_to_target_lab_to_target_shmem_info_num from_presLang_presLang_tap_config from_source_to_flat_source_to_flat_config from_source_to_flat_source_to_flat_environment from_source_to_flat_source_to_flat_environment_store from_source_to_flat_source_to_flat_glob_info from_source_to_flat_source_to_flat_next_indices from_source_to_flat_source_to_flat_var_name from_stackLang_stackLang_store_name from_stack_to_lab_stack_to_lab_config from_wordLang_wordLang_exp from_wordLang_wordLang_prog from_word_to_stack_word_to_stack_config from_word_to_word_word_to_word_config)
open wordLang (prog)
open word_alloc (canonize_moves canonize_moves_aux even_list every_even_colour get_coalescecost get_live_exp get_spillcost heu_max heu_max_all heu_merge_call list_next_var_rename next_var_rename numset_list_insert option_lookup total_colour)
open word_copy (copy_prop copy_prop_inst copy_prop_move copy_prop_prog copy_prop_share copy_state empty_eq lookup_eq lookup_eq_imm lookup_store_eq merge_eqs remove_eq remove_eqs set_eq set_store_eq)
open word_cse (OpCurrHeapToNumList add_to_data add_to_data_aux add_to_data_const add_to_load_aux arithOpToNum arithReads arithToNumList arithWrites bm_inter_eq bm_inter_eq_acc can_mem_arith canonicalArith canonicalFp canonicalImmReg canonicalImmReg' canonicalMoveRegs canonicalMultRegs canonicalRegs canonicalRegs' dest_Var empty_data firstRegOfArith fpToNumList fpWrites instToNumList intToNum invalidate_data invalidate_regs is_store keep_data knowledge listCmp loadToNumList map_insert memOpToNum merge_data regImmToNumList register_read register_reads shiftToNum word_common_subexp_elim word_cse word_cseInst)
open word_inst (is_Lookup_CurrHeap pull_ops three_to_two_reg three_to_two_reg_prog)
open word_simp (const_fp_move_cs dest_If dest_If_Eq_Imm dest_Seq dest_Seq_Assign_Const push_out_if push_out_if_aux)
open word_to_stack (format_var handler_slots insert_bitmap perf_rbp perf_rsp stack_arg_count)
open word_to_word (next_n_oracle)
open word_unreach (Seq_assoc_right SimpSeq dest_Seq_Move merge_moves remove_unreach)

/- HOL4: from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp))
    (list_mapi_0_lam_lam_pair_CASE_ x_v y_stamp x_i) =
  cv_list_mapi_0_lam_lam_pair_CASE_' (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) x_v)
    (cv$Num y_stamp) (cv$Num x_i) -/
theorem cv_list_mapi_0_lam_lam_pair_CASE_'_thm {α : Type} [Nonempty α] (x_v : List (mlstring × List α)) (y_stamp : Nat) (x_i : Nat) (f_a : α → cv) :
    from_list
        (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp))
        (list_mapi_0_lam_lam_pair_CASE_ x_v y_stamp x_i) =
      cv_list_mapi_0_lam_lam_pair_CASE_' (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) x_v)
        (cv.Num y_stamp) (cv.Num x_i) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_unit x_xs) =
  cv_list_enc_prod_enc_num_enc_unit (from_list (from_pair cv$Num from_unit) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_unit_thm (x_xs : List (Nat × Unit)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_unit x_xs) =
      cv_list_enc_prod_enc_num_enc_unit (from_list (from_pair cv.Num from_unit) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_sour x_xs) =
  cv_list_enc_prod_enc_num_enc_sour (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_sour_thm (x_xs : List (Nat × environment)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_sour x_xs) =
      cv_list_enc_prod_enc_num_enc_sour (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_prod x_xs) =
  cv_list_enc_prod_enc_num_enc_prod (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_prod_thm (x_xs : List (Nat × Nat × bvi.exp)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_prod x_xs) =
      cv_list_enc_prod_enc_num_enc_prod (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_prod_3 x_xs) =
  cv_list_enc_prod_enc_num_enc_prod_3 (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_prod_3_thm (x_xs : List (Nat × Nat × closLang.exp)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_prod_3 x_xs) =
      cv_list_enc_prod_enc_num_enc_prod_3
        (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_prod_2 x_xs) =
  cv_list_enc_prod_enc_num_enc_prod_2 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_prod_2_thm (x_xs : List (Nat × Nat × bvl.exp)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_prod_2 x_xs) =
      cv_list_enc_prod_enc_num_enc_prod_2 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_o_su x_xs) =
  cv_list_enc_prod_enc_num_enc_o_su (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_o_su_thm (x_xs : List (Nat × spt Nat)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_o_su x_xs) =
      cv_list_enc_prod_enc_num_enc_o_su (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_o_su_2 x_xs) =
  cv_list_enc_prod_enc_num_enc_o_su_2
    (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_o_su_2_thm (x_xs : List (Nat × spt environment)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_o_su_2 x_xs) =
      cv_list_enc_prod_enc_num_enc_o_su_2
        (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_num_ x_xs) =
  cv_list_enc_prod_enc_num_enc_num_ (from_list (from_pair cv$Num cv$Num) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_num__thm (x_xs : List (Nat × Nat)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_num_ x_xs) =
      cv_list_enc_prod_enc_num_enc_num_ (from_list (from_pair cv.Num cv.Num) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_num_enc_clos x_xs) =
  cv_list_enc_prod_enc_num_enc_clos (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx) x_xs) -/
theorem cv_list_enc_prod_enc_num_enc_clos_thm (x_xs : List (Nat × val_approx)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_num_enc_clos x_xs) =
      cv_list_enc_prod_enc_num_enc_clos (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_mlstring_enc x_xs) =
  cv_list_enc_prod_enc_mlstring_enc
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) x_xs) -/
theorem cv_list_enc_prod_enc_mlstring_enc_thm (x_xs : List (mlstring × Nat × Nat)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_mlstring_enc x_xs) =
      cv_list_enc_prod_enc_mlstring_enc
        (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_mlstring_enc_3 x_xs) =
  cv_list_enc_prod_enc_mlstring_enc_3
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))) x_xs) -/
theorem cv_list_enc_prod_enc_mlstring_enc_3_thm (x_xs : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_mlstring_enc_3 x_xs) =
      cv_list_enc_prod_enc_mlstring_enc_3
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
          x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_prod_enc_mlstring_enc_2 x_xs) =
  cv_list_enc_prod_enc_mlstring_enc_2
    (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_xs) -/
theorem cv_list_enc_prod_enc_mlstring_enc_2_thm (x_xs : List (mlstring × var_name)) :
    from_misc_misc_app_list cv.Num (list_enc_prod_enc_mlstring_enc_2 x_xs) =
      cv_list_enc_prod_enc_mlstring_enc_2
        (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_option_enc_o_sum_enc_ x_xs) =
  cv_list_enc_option_enc_o_sum_enc_ (from_list (from_option (from_sptree_sptree_spt cv$Num)) x_xs) -/
theorem cv_list_enc_option_enc_o_sum_enc__thm (x_xs : List (Option (spt Nat))) :
    from_misc_misc_app_list cv.Num (list_enc_option_enc_o_sum_enc_ x_xs) =
      cv_list_enc_option_enc_o_sum_enc_ (from_list (from_option (from_sptree_sptree_spt cv.Num)) x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_mlstring_enc_recordty x_xs) =
  cv_list_enc_mlstring_enc_recordty (from_list from_mlstring_mlstring_mlstring x_xs) -/
theorem cv_list_enc_mlstring_enc_recordty_thm (x_xs : List mlstring) :
    from_misc_misc_app_list cv.Num (list_enc_mlstring_enc_recordty x_xs) =
      cv_list_enc_mlstring_enc_recordty (from_list from_mlstring_mlstring_mlstring x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_lab_to_target_shmem_i x_xs) =
  cv_list_enc_lab_to_target_shmem_i (from_list from_lab_to_target_lab_to_target_shmem_info_num x_xs) -/
theorem cv_list_enc_lab_to_target_shmem_i_thm (x_xs : List shmem_info_num) :
    from_misc_misc_app_list cv.Num (list_enc_lab_to_target_shmem_i x_xs) =
      cv_list_enc_lab_to_target_shmem_i (from_list from_lab_to_target_lab_to_target_shmem_info_num x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_ffi_ffiname_enc x_xs) =
  cv_list_enc_ffi_ffiname_enc (from_list from_ffi_ffi_ffiname x_xs) -/
theorem cv_list_enc_ffi_ffiname_enc_thm (x_xs : List ffiname) :
    from_misc_misc_app_list cv.Num (list_enc_ffi_ffiname_enc x_xs) =
      cv_list_enc_ffi_ffiname_enc (from_list from_ffi_ffi_ffiname x_xs) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (list_enc_char_enc x_xs) = cv_list_enc_char_enc (from_list from_char x_xs) -/
theorem cv_list_enc_char_enc_thm (x_xs : List char) :
    from_misc_misc_app_list cv.Num (list_enc_char_enc x_xs) = cv_list_enc_char_enc (from_list from_char x_xs) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_num_enc' x_xs) =
  cv_list_enc'_num_enc' (from_list cv$Num x_xs) -/
theorem cv_list_enc'_num_enc'_thm (x_xs : List Nat) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_num_enc' x_xs) =
      cv_list_enc'_num_enc' (from_list cv.Num x_xs) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_closLang_const_part_ x_xs) =
  cv_list_enc'_closLang_const_part_ (from_list from_closLang_closLang_const_part x_xs) -/
theorem cv_list_enc'_closLang_const_part__thm (x_xs : List const_part) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_closLang_const_part_ x_xs) =
      cv_list_enc'_closLang_const_part_ (from_list from_closLang_closLang_const_part x_xs) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_chr_enc' x_xs) =
  cv_list_enc'_chr_enc' (from_list from_char x_xs) -/
theorem cv_list_enc'_chr_enc'_thm (x_xs : List char) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc'_chr_enc' x_xs) =
      cv_list_enc'_chr_enc' (from_list from_char x_xs) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (zero_labs_acc_of v acc) =
  cv_lab_to_target_zero_labs_acc_of (from_labLang_labLang_asm_with_lab v) (from_sptree_sptree_spt from_unit acc) -/
theorem cv_lab_to_target_zero_labs_acc_of_thm (v : asm_with_lab) (acc : spt Unit) :
    from_sptree_sptree_spt from_unit (zero_labs_acc_of v acc) =
      cv_lab_to_target_zero_labs_acc_of (from_labLang_labLang_asm_with_lab v) (from_sptree_sptree_spt from_unit acc) := by replayed

/- HOL4:  [.]
b2c (zero_labs_acc_exist labs code) =
  cv_lab_to_target_zero_labs_acc_exist (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) labs)
    (from_list from_labLang_labLang_sec code) -/
theorem cv_lab_to_target_zero_labs_acc_exist_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (labs : spt (spt α)) (code : List sec) :
    from_to f_a t_a →
      b2c (zero_labs_acc_exist labs code) =
        cv_lab_to_target_zero_labs_acc_exist (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) labs)
          (from_list from_labLang_labLang_sec code) := by replayed

/- HOL4: lab_to_target_upd_lab_len_pre pos v ⇒
  from_list from_labLang_labLang_sec (upd_lab_len pos v) =
  cv_lab_to_target_upd_lab_len (cv$Num pos) (from_list from_labLang_labLang_sec v) -/
theorem cv_lab_to_target_upd_lab_len_thm (pos : Nat) (v : List sec) :
    lab_to_target_upd_lab_len_pre pos v →
      from_list from_labLang_labLang_sec (upd_lab_len pos v) =
        cv_lab_to_target_upd_lab_len (cv.Num pos) (from_list from_labLang_labLang_sec v) := by replayed

/- HOL4: from_pair cv$Num (from_list (from_pair cv$Num cv$Num)) (section_labels pos v labs) =
  cv_lab_to_target_section_labels (cv$Num pos) (from_list from_labLang_labLang_line v)
    (from_list (from_pair cv$Num cv$Num) labs) -/
theorem cv_lab_to_target_section_labels_thm (pos : Nat) (v : List line) (labs : List (Nat × Nat)) :
    from_pair cv.Num (from_list (from_pair cv.Num cv.Num)) (section_labels pos v labs) =
      cv_lab_to_target_section_labels (cv.Num pos) (from_list from_labLang_labLang_line v)
        (from_list (from_pair cv.Num cv.Num) labs) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (sec_get_zero_labs_acc v acc) =
  cv_lab_to_target_sec_get_zero_labs_acc (from_labLang_labLang_sec v) (from_sptree_sptree_spt from_unit acc) -/
theorem cv_lab_to_target_sec_get_zero_labs_acc_thm (v : sec) (acc : spt Unit) :
    from_sptree_sptree_spt from_unit (sec_get_zero_labs_acc v acc) =
      cv_lab_to_target_sec_get_zero_labs_acc (from_labLang_labLang_sec v) (from_sptree_sptree_spt from_unit acc) := by replayed

/- HOL4: cv$Num v.reg =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.reg (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_reg_thm (v : shmem_info_num) :
    cv.Num (shmem_info_num.reg v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.reg (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: from_word v.nbytes =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_nbytes_thm (v : shmem_info_num) :
    from_word (shmem_info_num.nbytes v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: cv$Num v.exit_pc =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_exit_pc_thm (v : shmem_info_num) :
    cv.Num (shmem_info_num.exit_pc v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: cv$Num v.entry_pc =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_entry_pc_thm (v : shmem_info_num) :
    cv.Num (shmem_info_num.entry_pc v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: cv$Num v.addr_reg =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_addr_reg_thm (v : shmem_info_num) :
    cv.Num (shmem_info_num.addr_reg v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: from_int v.addr_off =
  cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off (from_lab_to_target_lab_to_target_shmem_info_num v) -/
theorem cv_lab_to_target_recordtype_shmem_info_num_seldef_addr_off_thm (v : shmem_info_num) :
    from_int (shmem_info_num.addr_off v) =
      cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off (from_lab_to_target_lab_to_target_shmem_info_num v) := by replayed

/- HOL4: from_list from_lab_to_target_lab_to_target_shmem_info_num v.shmem_extra =
  cv_lab_to_target_recordtype.config.seldef.shmem_extra (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_shmem_extra_thm (v : lab_to_target.config) :
    from_list from_lab_to_target_lab_to_target_shmem_info_num (lab_to_target.config.shmem_extra v) =
      cv_lab_to_target_recordtype.config.seldef.shmem_extra (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) v.sec_pos_len =
  cv_lab_to_target_recordtype.config.seldef.sec_pos_len (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_sec_pos_len_thm (v : lab_to_target.config) :
    from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) (lab_to_target.config.sec_pos_len v) =
      cv_lab_to_target_recordtype.config.seldef.sec_pos_len (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: cv$Num v.pos = cv_lab_to_target_recordtype.config.seldef.pos (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_pos_thm (v : lab_to_target.config) :
    cv.Num (lab_to_target.config.pos v) =
      cv_lab_to_target_recordtype.config.seldef.pos (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) v.labels =
  cv_lab_to_target_recordtype.config.seldef.labels (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_labels_thm (v : lab_to_target.config) :
    from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) (lab_to_target.config.labels v) =
      cv_lab_to_target_recordtype.config.seldef.labels (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: cv$Num v.init_clock = cv_lab_to_target_recordtype.config.seldef.init_clock (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_init_clock_thm (v : lab_to_target.config) :
    cv.Num (lab_to_target.config.init_clock v) =
      cv_lab_to_target_recordtype.config.seldef.init_clock (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: cv$Num v.hash_size = cv_lab_to_target_recordtype.config.seldef.hash_size (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_hash_size_thm (v : lab_to_target.config) :
    cv.Num (lab_to_target.config.hash_size v) =
      cv_lab_to_target_recordtype.config.seldef.hash_size (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: from_option (from_list from_ffi_ffi_ffiname) v.ffi_names =
  cv_lab_to_target_recordtype.config.seldef.ffi_names (from_lab_to_target_lab_to_target_config v) -/
theorem cv_lab_to_target_recordtype_config_seldef_ffi_names_thm (v : lab_to_target.config) :
    from_option (from_list from_ffi_ffi_ffiname) (lab_to_target.config.ffi_names v) =
      cv_lab_to_target_recordtype.config.seldef.ffi_names (from_lab_to_target_lab_to_target_config v) := by replayed

/- HOL4: from_list from_word (prog_to_bytes v) = cv_lab_to_target_prog_to_bytes (from_list from_labLang_labLang_sec v) -/
theorem cv_lab_to_target_prog_to_bytes_thm (v : List sec) :
    from_list from_word (prog_to_bytes v) = cv_lab_to_target_prog_to_bytes (from_list from_labLang_labLang_sec v) := by replayed

/- HOL4: lab_to_target_pad_section_pre nop v aux ⇒
  from_list from_labLang_labLang_line (pad_section nop v aux) =
  cv_lab_to_target_pad_section (from_list from_word nop) (from_list from_labLang_labLang_line v)
    (from_list from_labLang_labLang_line aux) -/
theorem cv_lab_to_target_pad_section_thm (nop : List (word (Fin 8))) (v : List line) (aux : List line) :
    lab_to_target_pad_section_pre nop v aux →
      from_list from_labLang_labLang_line (pad_section nop v aux) =
        cv_lab_to_target_pad_section (from_list from_word nop) (from_list from_labLang_labLang_line v)
          (from_list from_labLang_labLang_line aux) := by replayed

/- HOL4: from_list from_labLang_labLang_sec (pad_code nop v) =
  cv_lab_to_target_pad_code (from_list from_word nop) (from_list from_labLang_labLang_sec v) -/
theorem cv_lab_to_target_pad_code_thm (nop : List (word (Fin 8))) (v : List sec) :
    from_list from_labLang_labLang_sec (pad_code nop v) =
      cv_lab_to_target_pad_code (from_list from_word nop) (from_list from_labLang_labLang_sec v) := by replayed

/- HOL4: from_list f_a (pad_bytes bytes len nop) =
  cv_lab_to_target_pad_bytes (from_list f_a bytes) (cv$Num len) (from_list f_a nop) -/
theorem cv_lab_to_target_pad_bytes_thm {α : Type} [Nonempty α] (f_a : α → cv) (bytes : List α) (len : Nat) (nop : List α) :
    from_list f_a (pad_bytes bytes len nop) =
      cv_lab_to_target_pad_bytes (from_list f_a bytes) (cv.Num len) (from_list f_a nop) := by replayed

/- HOL4:  [.] from_list f_a (list_add_if_fresh e v) = cv_lab_to_target_list_add_if_fresh (f_a e) (from_list f_a v) -/
theorem cv_lab_to_target_list_add_if_fresh_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (e : α) (v : List α) :
    from_to f_a t_a → from_list f_a (list_add_if_fresh e v) = cv_lab_to_target_list_add_if_fresh (f_a e) (from_list f_a v) := by replayed

/- HOL4: from_pair (from_list from_labLang_labLang_line) cv$Num (lines_upd_lab_len pos v acc) =
  cv_lab_to_target_lines_upd_lab_len (cv$Num pos) (from_list from_labLang_labLang_line v)
    (from_list from_labLang_labLang_line acc) -/
theorem cv_lab_to_target_lines_upd_lab_len_thm (pos : Nat) (v : List line) (acc : List line) :
    from_pair (from_list from_labLang_labLang_line) cv.Num (lines_upd_lab_len pos v acc) =
      cv_lab_to_target_lines_upd_lab_len (cv.Num pos) (from_list from_labLang_labLang_line v)
        (from_list from_labLang_labLang_line acc) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (line_get_zero_labs_acc v acc) =
  cv_lab_to_target_line_get_zero_labs_acc (from_labLang_labLang_line v) (from_sptree_sptree_spt from_unit acc) -/
theorem cv_lab_to_target_line_get_zero_labs_acc_thm (v : line) (acc : spt Unit) :
    from_sptree_sptree_spt from_unit (line_get_zero_labs_acc v acc) =
      cv_lab_to_target_line_get_zero_labs_acc (from_labLang_labLang_line v) (from_sptree_sptree_spt from_unit acc) := by replayed

/- HOL4: from_list from_word (line_bytes v) = cv_lab_to_target_line_bytes (from_labLang_labLang_line v) -/
theorem cv_lab_to_target_line_bytes_thm (v : line) :
    from_list from_word (line_bytes v) = cv_lab_to_target_line_bytes (from_labLang_labLang_line v) := by replayed

/- HOL4: from_asm_asm_asm (lab_inst w v) = cv_lab_to_target_lab_inst (from_int w) (from_labLang_labLang_asm_with_lab v) -/
theorem cv_lab_to_target_lab_inst_thm (w : Int) (v : asm_with_lab) :
    from_asm_asm_asm (lab_inst w v) = cv_lab_to_target_lab_inst (from_int w) (from_labLang_labLang_asm_with_lab v) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (get_zero_labs_acc code) =
  cv_lab_to_target_get_zero_labs_acc (from_list from_labLang_labLang_sec code) -/
theorem cv_lab_to_target_get_zero_labs_acc_thm (code : List sec) :
    from_sptree_sptree_spt from_unit (get_zero_labs_acc code) =
      cv_lab_to_target_get_zero_labs_acc (from_list from_labLang_labLang_sec code) := by replayed

/- HOL4: lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info ⇒
  from_pair (from_list from_ffi_ffi_ffiname) (from_list from_lab_to_target_lab_to_target_shmem_info_num)
    (get_shmem_info v pos ffi_names shmem_info) =
  cv_lab_to_target_get_shmem_info (from_list from_labLang_labLang_sec v) (cv$Num pos)
    (from_list from_ffi_ffi_ffiname ffi_names) (from_list from_lab_to_target_lab_to_target_shmem_info_num shmem_info) -/
theorem cv_lab_to_target_get_shmem_info_thm (v : List sec) (pos : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) :
    lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info →
      from_pair (from_list from_ffi_ffi_ffiname) (from_list from_lab_to_target_lab_to_target_shmem_info_num)
          (get_shmem_info v pos ffi_names shmem_info) =
        cv_lab_to_target_get_shmem_info (from_list from_labLang_labLang_sec v) (cv.Num pos)
          (from_list from_ffi_ffi_ffiname ffi_names)
          (from_list from_lab_to_target_lab_to_target_shmem_info_num shmem_info) := by replayed

/- HOL4: from_pair from_ffi_ffi_shmem_op from_word (get_memop_info v) = cv_lab_to_target_get_memop_info (from_asm_asm_memop v) -/
theorem cv_lab_to_target_get_memop_info_thm (v : memop) :
    from_pair from_ffi_ffi_shmem_op from_word (get_memop_info v) = cv_lab_to_target_get_memop_info (from_asm_asm_memop v) := by replayed

/- HOL4: from_labLang_labLang_lab (get_label v) = cv_lab_to_target_get_label (from_labLang_labLang_asm_with_lab v) -/
theorem cv_lab_to_target_get_label_thm (v : asm_with_lab) :
    from_labLang_labLang_lab (get_label v) = cv_lab_to_target_get_label (from_labLang_labLang_asm_with_lab v) := by replayed

/- HOL4: from_int (get_jump_offset v ffis labs pos) =
  cv_lab_to_target_get_jump_offset (from_labLang_labLang_asm_with_lab v) (from_list from_ffi_ffi_ffiname ffis)
    (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) labs) (cv$Num pos) -/
theorem cv_lab_to_target_get_jump_offset_thm (v : asm_with_lab) (ffis : List ffiname) (labs : spt (spt Nat)) (pos : Nat) :
    from_int (get_jump_offset v ffis labs pos) =
      cv_lab_to_target_get_jump_offset (from_labLang_labLang_asm_with_lab v) (from_list from_ffi_ffi_ffiname ffis)
        (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) labs) (cv.Num pos) := by replayed

/- HOL4:  [.] cv$Num (get_ffi_index ffis s) = cv_lab_to_target_get_ffi_index (from_list f_a ffis) (f_a s) -/
theorem cv_lab_to_target_get_ffi_index_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (ffis : List α) (s : α) :
    from_to f_a t_a → cv.Num (get_ffi_index ffis s) = cv_lab_to_target_get_ffi_index (from_list f_a ffis) (f_a s) := by replayed

/- HOL4: cv$Num (find_pos v labs) =
  cv_lab_to_target_find_pos (from_labLang_labLang_lab v) (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) labs) -/
theorem cv_lab_to_target_find_pos_thm (v : lab) (labs : spt (spt Nat)) :
    cv.Num (find_pos v labs) =
      cv_lab_to_target_find_pos (from_labLang_labLang_lab v) (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) labs) := by replayed

/- HOL4: from_list from_ffi_ffi_ffiname (find_ffi_names v) =
  cv_lab_to_target_find_ffi_names (from_list from_labLang_labLang_sec v) -/
theorem cv_lab_to_target_find_ffi_names_thm (v : List sec) :
    from_list from_ffi_ffi_ffiname (find_ffi_names v) =
      cv_lab_to_target_find_ffi_names (from_list from_labLang_labLang_sec v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) (compute_labels_alt pos v labs) =
  cv_lab_to_target_compute_labels_alt (cv$Num pos) (from_list from_labLang_labLang_sec v)
    (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) labs) -/
theorem cv_lab_to_target_compute_labels_alt_thm (pos : Nat) (v : List sec) (labs : spt (spt Nat)) :
    from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) (compute_labels_alt pos v labs) =
      cv_lab_to_target_compute_labels_alt (cv.Num pos) (from_list from_labLang_labLang_sec v)
        (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) labs) := by replayed

/- HOL4: from_list from_labLang_labLang_line (add_nop nop v) =
  cv_lab_to_target_add_nop (from_list from_word nop) (from_list from_labLang_labLang_line v) -/
theorem cv_lab_to_target_add_nop_thm (nop : List (word (Fin 8))) (v : List line) :
    from_list from_labLang_labLang_line (add_nop nop v) =
      cv_lab_to_target_add_nop (from_list from_word nop) (from_list from_labLang_labLang_line v) := by replayed

/- HOL4: b2c (not_skip l) = cv_lab_filter_not_skip (from_labLang_labLang_line l) -/
theorem cv_lab_filter_not_skip_thm (l : line) :
    b2c (not_skip l) = cv_lab_filter_not_skip (from_labLang_labLang_line l) := by replayed

/- HOL4: from_list from_labLang_labLang_sec (filter_skip v) = cv_lab_filter_filter_skip (from_list from_labLang_labLang_sec v) -/
theorem cv_lab_filter_filter_skip_thm (v : List sec) :
    from_list from_labLang_labLang_sec (filter_skip v) = cv_lab_filter_filter_skip (from_list from_labLang_labLang_sec v) := by replayed

/- HOL4: insert_listCmp_pre k v v0 ⇒
  from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_b (insert_listCmp k v v0) =
  cv_insert_listCmp (from_list cv$Num k) (f_b v) (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_b v0) -/
theorem cv_insert_listCmp_thm {β : Type} [Nonempty β] (k : List Nat) (v : β) (v0 : balanced_map (List Nat) β) (f_b : β → cv) :
    insert_listCmp_pre k v v0 →
      from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_b (insert_listCmp k v v0) =
        cv_insert_listCmp (from_list cv.Num k) (f_b v)
          (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_b v0) := by replayed

/- HOL4: from_option (from_pair cv$Num from_stackLang_stackLang_store_name) (INDEX_FIND_0_lam___store_list x_v y_name x_i) =
  cv_INDEX_FIND_0_lam___store_list (from_list from_stackLang_stackLang_store_name x_v)
    (from_stackLang_stackLang_store_name y_name) (cv$Num x_i) -/
theorem cv_INDEX_FIND_0_lam___store_list_thm (x_v : List store_name) (y_name : store_name) (x_i : Nat) :
    from_option (from_pair cv.Num from_stackLang_stackLang_store_name) (INDEX_FIND_0_lam___store_list x_v y_name x_i) =
      cv_INDEX_FIND_0_lam___store_list (from_list from_stackLang_stackLang_store_name x_v)
        (from_stackLang_stackLang_store_name y_name) (cv.Num x_i) := by replayed

/- HOL4: from_list cv$Num (genlist_0_lam___2 x_v x_i) = cv_genlist_0_lam___2 (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam___2_thm (x_v : Nat) (x_i : Nat) :
    from_list cv.Num (genlist_0_lam___2 x_v x_i) = cv_genlist_0_lam___2 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (FOLDR_sec_get_zero_labs_acc_LN x_v x_e) =
  cv_FOLDR_sec_get_zero_labs_acc_LN (from_list from_labLang_labLang_sec x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem cv_FOLDR_sec_get_zero_labs_acc_LN_thm (x_v : List sec) (x_e : spt Unit) :
    from_sptree_sptree_spt from_unit (FOLDR_sec_get_zero_labs_acc_LN x_v x_e) =
      cv_FOLDR_sec_get_zero_labs_acc_LN (from_list from_labLang_labLang_sec x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (FOLDR_line_get_zero_labs_acc x_v x_e) =
  cv_FOLDR_line_get_zero_labs_acc (from_list from_labLang_labLang_line x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem cv_FOLDR_line_get_zero_labs_acc_thm (x_v : List line) (x_e : spt Unit) :
    from_sptree_sptree_spt from_unit (FOLDR_line_get_zero_labs_acc x_v x_e) =
      cv_FOLDR_line_get_zero_labs_acc (from_list from_labLang_labLang_line x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc_ x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc_ (from_list (from_pair cv$Num cv$Num) x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__thm (x_v : List (Nat × Nat)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc_ x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc_ (from_list (from_pair cv.Num cv.Num) x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__9 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__9 (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__9_thm (x_v : List (Nat × Nat × closLang.exp)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__9 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__9 (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__8 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__8 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__8_thm (x_v : List (Nat × Nat × bvl.exp)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__8 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__8 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__7 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__7 (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__7_thm (x_v : List (Nat × Nat × bvi.exp)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__7 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__7 (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__6 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__6 (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__6_thm (x_v : List (Nat × environment)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__6 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__6
        (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__5 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__5
    (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__5_thm (x_v : List (Nat × spt environment)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__5 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__5
        (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__4 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__4
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__4_thm (x_v : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__4 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__4
        (from_list
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
          x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__3 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__3
    (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__3_thm (x_v : List (mlstring × var_name)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__3 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__3
        (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__2 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__2 (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__2_thm (x_v : List (Nat × spt Nat)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__2 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__2 (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__1 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__1
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__1_thm (x_v : List (mlstring × Nat × Nat)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__1 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__1
        (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__11 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__11 (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__11_thm (x_v : List (Nat × val_approx)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__11 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__11 (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_prod_enc__10 x_v x_e) =
  cv_FOLDR_lam_lam_Append_prod_enc__10 (from_list (from_pair cv$Num from_unit) x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_prod_enc__10_thm (x_v : List (Nat × Unit)) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_prod_enc__10 x_v x_e) =
      cv_FOLDR_lam_lam_Append_prod_enc__10 (from_list (from_pair cv.Num from_unit) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_option_en x_v x_e) =
  cv_FOLDR_lam_lam_Append_option_en (from_list (from_option (from_sptree_sptree_spt cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_option_en_thm (x_v : List (Option (spt Nat))) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_option_en x_v x_e) =
      cv_FOLDR_lam_lam_Append_option_en (from_list (from_option (from_sptree_sptree_spt cv.Num)) x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_mlstring_ x_v x_e) =
  cv_FOLDR_lam_lam_Append_mlstring_ (from_list from_mlstring_mlstring_mlstring x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_mlstring__thm (x_v : List mlstring) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_mlstring_ x_v x_e) =
      cv_FOLDR_lam_lam_Append_mlstring_ (from_list from_mlstring_mlstring_mlstring x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_lab_to_ta x_v x_e) =
  cv_FOLDR_lam_lam_Append_lab_to_ta (from_list from_lab_to_target_lab_to_target_shmem_info_num x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_lab_to_ta_thm (x_v : List shmem_info_num) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_lab_to_ta x_v x_e) =
      cv_FOLDR_lam_lam_Append_lab_to_ta (from_list from_lab_to_target_lab_to_target_shmem_info_num x_v)
        (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_ffi_ffina x_v x_e) =
  cv_FOLDR_lam_lam_Append_ffi_ffina (from_list from_ffi_ffi_ffiname x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_ffi_ffina_thm (x_v : List ffiname) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_ffi_ffina x_v x_e) =
      cv_FOLDR_lam_lam_Append_ffi_ffina (from_list from_ffi_ffi_ffiname x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (FOLDR_lam_lam_Append_char_enc_ x_v x_e) =
  cv_FOLDR_lam_lam_Append_char_enc_ (from_list from_char x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem cv_FOLDR_lam_lam_Append_char_enc__thm (x_v : List char) (x_e : app_list Nat) :
    from_misc_misc_app_list cv.Num (FOLDR_lam_lam_Append_char_enc_ x_v x_e) =
      cv_FOLDR_lam_lam_Append_char_enc_ (from_list from_char x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: from_misc_misc_app_list from_mlstring_mlstring_mlstring (FOLDL_emit_symbol_Nil x_v x_e) =
  cv_FOLDL_emit_symbol_Nil
    (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num))) x_v)
    (from_misc_misc_app_list from_mlstring_mlstring_mlstring x_e) -/
theorem cv_FOLDL_emit_symbol_Nil_thm {α : Type} [Nonempty α] (x_v : List (α × mlstring × Nat × Nat)) (x_e : app_list mlstring) (f_a : α → cv) :
    from_misc_misc_app_list from_mlstring_mlstring_mlstring (FOLDL_emit_symbol_Nil x_v x_e) =
      cv_FOLDL_emit_symbol_Nil
        (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num))) x_v)
        (from_misc_misc_app_list from_mlstring_mlstring_mlstring x_e) := by replayed

/- HOL4: cv$Num v.pat_heuristic =
  cv_flat_pattern_recordtype.config.seldef.pat_heuristic (from_flat_pattern_flat_pattern_config v) -/
theorem cv_flat_pattern_recordtype_config_seldef_pat_heuristic_thm (v : flat_pattern.config) :
    cv.Num (flat_pattern.config.pat_heuristic v) =
      cv_flat_pattern_recordtype.config.seldef.pat_heuristic (from_flat_pattern_flat_pattern_config v) := by replayed

/- HOL4: from_list from_labLang_labLang_line (FILTER_not_skip x_v) =
  cv_FILTER_not_skip (from_list from_labLang_labLang_line x_v) -/
theorem cv_FILTER_not_skip_thm (x_v : List line) :
    from_list from_labLang_labLang_line (FILTER_not_skip x_v) =
      cv_FILTER_not_skip (from_list from_labLang_labLang_line x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (FILTER_lam_pair_CASE_lam_lam__ x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam__ (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___thm (x_v : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (FILTER_lam_pair_CASE_lam_lam__ x_v) =
      cv_FILTER_lam_pair_CASE_lam_lam__ (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_list (from_pair from_stackLang_stackLang_store_name cv$Num) (FILTER_lam_pair_CASE_lam_lam___3 x_v y_ds y_cs) =
  cv_FILTER_lam_pair_CASE_lam_lam___3 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_word_copy_word_copy_copy_state y_ds) (from_word_copy_word_copy_copy_state y_cs) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___3_thm (x_v : List (store_name × Nat)) (y_ds : copy_state) (y_cs : copy_state) :
    from_list (from_pair from_stackLang_stackLang_store_name cv.Num) (FILTER_lam_pair_CASE_lam_lam___3 x_v y_ds y_cs) =
      cv_FILTER_lam_pair_CASE_lam_lam___3 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
        (from_word_copy_word_copy_copy_state y_ds) (from_word_copy_word_copy_copy_state y_cs) := by replayed

/- HOL4: from_list (from_pair from_stackLang_stackLang_store_name cv$Num) (FILTER_lam_pair_CASE_lam_lam___2 x_v y_v0) =
  cv_FILTER_lam_pair_CASE_lam_lam___2 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_stackLang_stackLang_store_name y_v0) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___2_thm (x_v : List (store_name × Nat)) (y_v0 : store_name) :
    from_list (from_pair from_stackLang_stackLang_store_name cv.Num) (FILTER_lam_pair_CASE_lam_lam___2 x_v y_v0) =
      cv_FILTER_lam_pair_CASE_lam_lam___2 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
        (from_stackLang_stackLang_store_name y_v0) := by replayed

/- HOL4: from_list (from_pair from_stackLang_stackLang_store_name cv$Num) (FILTER_lam_pair_CASE_lam_lam___1 x_v y_d2) =
  cv_FILTER_lam_pair_CASE_lam_lam___1 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_word_cse_word_cse_knowledge y_d2) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___1_thm (x_v : List (store_name × Nat)) (y_d2 : knowledge) :
    from_list (from_pair from_stackLang_stackLang_store_name cv.Num) (FILTER_lam_pair_CASE_lam_lam___1 x_v y_d2) =
      cv_FILTER_lam_pair_CASE_lam_lam___1 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
        (from_word_cse_word_cse_knowledge y_d2) := by replayed

/- HOL4: cv$Num ffi_offset = cv$Num 16 -/
theorem cv_ffi_offset_thm : cv.Num ffi_offset = cv.Num 16 := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (word_to_string n) = cv_export_word_to_string (cv$Num n) -/
theorem cv_export_word_to_string_thm (n : Nat) :
    from_mlstring_mlstring_mlstring («export».word_to_string n) = cv_export_word_to_string (cv.Num n) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring preamble = cv_export_preamble (cv$Num 0) -/
theorem cv_export_preamble_thm :
    from_list from_mlstring_mlstring_mlstring «export».preamble = cv_export_preamble (cv.Num 0) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring newl_strlit = cv_export_newl_strlit (cv$Num 0) -/
theorem cv_export_newl_strlit_thm :
    from_mlstring_mlstring_mlstring «export».newl_strlit = cv_export_newl_strlit (cv.Num 0) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring (escape_sym_char ch) = cv_export_escape_sym_char (from_char ch) -/
theorem cv_export_escape_sym_char_thm (ch : char) :
    from_mlstring_mlstring_mlstring («export».escape_sym_char ch) = cv_export_escape_sym_char (from_char ch) := by replayed

/- HOL4: from_misc_misc_app_list from_mlstring_mlstring_mlstring (emit_symbols lsyms) =
  cv_export_emit_symbols
    (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num))) lsyms) -/
theorem cv_export_emit_symbols_thm {α : Type} [Nonempty α] (lsyms : List (α × mlstring × Nat × Nat)) (f_a : α → cv) :
    from_misc_misc_app_list from_mlstring_mlstring_mlstring («export».emit_symbols lsyms) =
      cv_export_emit_symbols
        (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num))) lsyms) := by replayed

/- HOL4: from_misc_misc_app_list from_mlstring_mlstring_mlstring (emit_symbol appl v) =
  cv_export_emit_symbol (from_misc_misc_app_list from_mlstring_mlstring_mlstring appl)
    (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) v) -/
theorem cv_export_emit_symbol_thm {α : Type} [Nonempty α] (appl : app_list mlstring) (v : α × mlstring × Nat × Nat) (f_a : α → cv) :
    from_misc_misc_app_list from_mlstring_mlstring_mlstring («export».emit_symbol appl v) =
      cv_export_emit_symbol (from_misc_misc_app_list from_mlstring_mlstring_mlstring appl)
        (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (data_section word_directive ret) =
  cv_export_data_section (from_list from_char word_directive) (b2c ret) -/
theorem cv_export_data_section_thm (word_directive : List char) (ret : Prop) :
    from_list from_mlstring_mlstring_mlstring («export».data_section word_directive ret) =
      cv_export_data_section (from_list from_char word_directive) (b2c ret) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring data_buffer = cv_export_data_buffer (cv$Num 0) -/
theorem cv_export_data_buffer_thm :
    from_list from_mlstring_mlstring_mlstring «export».data_buffer = cv_export_data_buffer (cv.Num 0) := by replayed

/- HOL4: from_mlstring_mlstring_mlstring comm_strlit = cv_export_comm_strlit (cv$Num 0) -/
theorem cv_export_comm_strlit_thm :
    from_mlstring_mlstring_mlstring «export».comm_strlit = cv_export_comm_strlit (cv.Num 0) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring code_buffer = cv_export_code_buffer (cv$Num 0) -/
theorem cv_export_code_buffer_thm :
    from_list from_mlstring_mlstring_mlstring «export».code_buffer = cv_export_code_buffer (cv.Num 0) := by replayed

/- HOL4: export_byte_to_string_pre b ⇒
  from_mlstring_mlstring_mlstring (byte_to_string b) = cv_export_byte_to_string (from_word b) -/
theorem cv_export_byte_to_string_thm (b : word (Fin 8)) :
    export_byte_to_string_pre b →
      from_mlstring_mlstring_mlstring («export».byte_to_string b) = cv_export_byte_to_string (from_word b) := by replayed

/- HOL4: b2c (every_name' m t) =
  cv_every_name' (cv$Num m) (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) t) -/
theorem cv_every_name'_thm (m : Nat) (t : spt Unit × spt Unit) :
    b2c (every_name' m t) =
      cv_every_name' (cv.Num m) (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) t) := by replayed

/- HOL4:  [.]
b2c (EVERY_lam_pair_CASE_lam_lam_LE x_v y_labs) =
  cv_EVERY_lam_pair_CASE_lam_lam_LE (from_list (from_pair cv$Num from_unit) x_v)
    (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) y_labs) -/
theorem cv_EVERY_lam_pair_CASE_lam_lam_LE_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (x_v : List (Nat × Unit)) (y_labs : spt (spt α)) :
    from_to f_a t_a →
      b2c (EVERY_lam_pair_CASE_lam_lam_LE x_v y_labs) =
        cv_EVERY_lam_pair_CASE_lam_lam_LE (from_list (from_pair cv.Num from_unit) x_v)
          (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) y_labs) := by replayed

/- HOL4: b2c (EVERY_lam_pair_CASE_lam_lam_CO x_v) = cv_EVERY_lam_pair_CASE_lam_lam_CO (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_EVERY_lam_pair_CASE_lam_lam_CO_thm (x_v : List (Nat × Nat)) :
    b2c (EVERY_lam_pair_CASE_lam_lam_CO x_v) = cv_EVERY_lam_pair_CASE_lam_lam_CO (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: b2c (EVERY_lam___IN_LIST_TO_SET x_v y_v) = cv_EVERY_lam___IN_LIST_TO_SET (from_list cv$Num x_v) (from_list cv$Num y_v) -/
theorem cv_EVERY_lam___IN_LIST_TO_SET_thm (x_v : List Nat) (y_v : List Nat) :
    b2c (EVERY_lam___IN_LIST_TO_SET x_v y_v) = cv_EVERY_lam___IN_LIST_TO_SET (from_list cv.Num x_v) (from_list cv.Num y_v) := by replayed

/- HOL4: b2c (EVERY_lam____MAP_FST_toAList_S x_v y_m) = cv_EVERY_lam____MAP_FST_toAList_S (from_list cv$Num x_v) (cv$Num y_m) -/
theorem cv_EVERY_lam____MAP_FST_toAList_S_thm (x_v : List Nat) (y_m : Nat) :
    b2c (EVERY_lam____MAP_FST_toAList_S x_v y_m) = cv_EVERY_lam____MAP_FST_toAList_S (from_list cv.Num x_v) (cv.Num y_m) := by replayed

/- HOL4: b2c (EVERY_keep_data_recordtype_kno x_v y_v) =
  cv_EVERY_keep_data_recordtype_kno (from_list cv$Num x_v) (from_word_cse_word_cse_knowledge y_v) -/
theorem cv_EVERY_keep_data_recordtype_kno_thm (x_v : List Nat) (y_v : knowledge) :
    b2c (EVERY_keep_data_recordtype_kno x_v y_v) =
      cv_EVERY_keep_data_recordtype_kno (from_list cv.Num x_v) (from_word_cse_word_cse_knowledge y_v) := by replayed

/- HOL4: (evaluate_dec_check_cons_dec_list_pre env_c v ⇒
   from_option
     (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp)) (check_cons_dec_list env_c v) =
   cv_evaluate_dec_check_cons_dec_list
     (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp) env_c) (from_list from_ast_ast_dec v)) ∧
  (evaluate_dec_check_cons_dec_pre env_c v ⇒
   from_option
     (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp)) (check_cons_dec env_c v) =
   cv_evaluate_dec_check_cons_dec
     (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp) env_c) (from_ast_ast_dec v)) -/
theorem cv_evaluate_dec_check_cons_dec_list_thm (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List dec) :
    ∀ (v_1 : dec),
      (evaluate_dec_check_cons_dec_list_pre env_c v →
          from_option
              (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp))
              (check_cons_dec_list env_c v) =
            cv_evaluate_dec_check_cons_dec_list
              (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp) env_c)
              (from_list from_ast_ast_dec v)) ∧
        (evaluate_dec_check_cons_dec_pre env_c v_1 →
          from_option
              (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp))
              (check_cons_dec env_c v_1) =
            cv_evaluate_dec_check_cons_dec
              (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp) env_c)
              (from_ast_ast_dec v_1)) := by replayed

/- HOL4: from_balanced_map_balanced_map_balanced_map f_a f_b empty = cv$Num 0 -/
theorem cv_empty_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    from_balanced_map_balanced_map_balanced_map f_a f_b empty = cv.Num 0 := by replayed

/- HOL4: do_con_checks_pre cenv v ⇒
  b2c (do_con_checks cenv v) =
  cv_do_con_checks
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp) cenv) (from_list from_backend_cv_con_check v) -/
theorem cv_do_con_checks_thm (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List con_check) :
    do_con_checks_pre cenv v →
      b2c (do_con_checks cenv v) =
        cv_do_con_checks
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
            (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp) cenv)
          (from_list from_backend_cv_con_check v) := by replayed

/- HOL4: cv$Num (small_shift_length conf) = cv_data_to_word_small_shift_length (from_data_to_word_data_to_word_config conf) -/
theorem cv_data_to_word_small_shift_length_thm (conf : data_to_word.config) :
    cv.Num (small_shift_length conf) = cv_data_to_word_small_shift_length (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: cv$Num (shift_length conf) = cv_data_to_word_shift_length (from_data_to_word_data_to_word_config conf) -/
theorem cv_data_to_word_shift_length_thm (conf : data_to_word.config) :
    cv.Num (shift_length conf) = cv_data_to_word_shift_length (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: cv$Num v.tag_bits = cv_data_to_word_recordtype.config.seldef.tag_bits (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_tag_bits_thm (v : data_to_word.config) :
    cv.Num (data_to_word.recordtype.config.seldef.tag_bits v) =
      cv_data_to_word_recordtype.config.seldef.tag_bits (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: cv$Num v.pad_bits = cv_data_to_word_recordtype.config.seldef.pad_bits (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_pad_bits_thm (v : data_to_word.config) :
    cv.Num (data_to_word.recordtype.config.seldef.pad_bits v) =
      cv_data_to_word_recordtype.config.seldef.pad_bits (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: cv$Num v.len_size = cv_data_to_word_recordtype.config.seldef.len_size (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_len_size_thm (v : data_to_word.config) :
    cv.Num (data_to_word.recordtype.config.seldef.len_size v) =
      cv_data_to_word_recordtype.config.seldef.len_size (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: cv$Num v.len_bits = cv_data_to_word_recordtype.config.seldef.len_bits (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_len_bits_thm (v : data_to_word.config) :
    cv.Num (data_to_word.recordtype.config.seldef.len_bits v) =
      cv_data_to_word_recordtype.config.seldef.len_bits (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_longdiv = cv_data_to_word_recordtype.config.seldef.has_longdiv (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_longdiv_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_longdiv v) =
      cv_data_to_word_recordtype.config.seldef.has_longdiv (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_imul = cv_data_to_word_recordtype.config.seldef.has_imul (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_imul_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_imul v) =
      cv_data_to_word_recordtype.config.seldef.has_imul (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_idiv = cv_data_to_word_recordtype.config.seldef.has_idiv (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_idiv_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_idiv v) =
      cv_data_to_word_recordtype.config.seldef.has_idiv (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_fp_tern = cv_data_to_word_recordtype.config.seldef.has_fp_tern (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_fp_tern_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_fp_tern v) =
      cv_data_to_word_recordtype.config.seldef.has_fp_tern (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_fp_ops = cv_data_to_word_recordtype.config.seldef.has_fp_ops (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_fp_ops_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_fp_ops v) =
      cv_data_to_word_recordtype.config.seldef.has_fp_ops (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.has_div = cv_data_to_word_recordtype.config.seldef.has_div (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_has_div_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.has_div v) =
      cv_data_to_word_recordtype.config.seldef.has_div (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: from_data_to_word_data_to_word_gc_kind v.gc_kind =
  cv_data_to_word_recordtype.config.seldef.gc_kind (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_gc_kind_thm (v : data_to_word.config) :
    from_data_to_word_data_to_word_gc_kind (data_to_word.recordtype.config.seldef.gc_kind v) =
      cv_data_to_word_recordtype.config.seldef.gc_kind (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.call_empty_ffi =
  cv_data_to_word_recordtype.config.seldef.call_empty_ffi (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_call_empty_ffi_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.call_empty_ffi v) =
      cv_data_to_word_recordtype.config.seldef.call_empty_ffi (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: b2c v.be = cv_data_to_word_recordtype.config.seldef.be (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_be_thm (v : data_to_word.config) :
    b2c (data_to_word.recordtype.config.seldef.be v) =
      cv_data_to_word_recordtype.config.seldef.be (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: from_asm_asm_arch_width v.arch_width =
  cv_data_to_word_recordtype.config.seldef.arch_width (from_data_to_word_data_to_word_config v) -/
theorem cv_data_to_word_recordtype_config_seldef_arch_width_thm (v : data_to_word.config) :
    from_asm_asm_arch_width (data_to_word.recordtype.config.seldef.arch_width v) =
      cv_data_to_word_recordtype.config.seldef.arch_width (from_data_to_word_data_to_word_config v) := by replayed

/- HOL4: from_data_to_word_data_to_word_word_op_type (lookup_word_op v) =
  cv_data_to_word_lookup_word_op (from_backend_common_backend_common_opw v) -/
theorem cv_data_to_word_lookup_word_op_thm (v : opw) :
    from_data_to_word_data_to_word_word_op_type (lookup_word_op v) =
      cv_data_to_word_lookup_word_op (from_backend_common_backend_common_opw v) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (get_names v) = cv_data_to_word_get_names (from_option (from_sptree_sptree_spt f_a) v) -/
theorem cv_data_to_word_get_names_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : Option (spt α)) :
    from_sptree_sptree_spt f_a (get_names v) = cv_data_to_word_get_names (from_option (from_sptree_sptree_spt f_a) v) := by replayed

/- HOL4: from_int (get_gen_size aw v) = cv_data_to_word_get_gen_size (from_asm_asm_arch_width aw) (from_list cv$Num v) -/
theorem cv_data_to_word_get_gen_size_thm (aw : arch_width) (v : List Nat) :
    from_int (get_gen_size aw v) = cv_data_to_word_get_gen_size (from_asm_asm_arch_width aw) (from_list cv.Num v) := by replayed

/- HOL4: from_asm_asm_fp (fp_uop_inst v) = cv_data_to_word_fp_uop_inst (from_fpSem_fpSem_fp_uop v) -/
theorem cv_data_to_word_fp_uop_inst_thm (v : fp_uop) :
    from_asm_asm_fp (fp_uop_inst v) = cv_data_to_word_fp_uop_inst (from_fpSem_fpSem_fp_uop v) := by replayed

/- HOL4: from_asm_asm_fp (fp_top_inst v) = cv_data_to_word_fp_top_inst (from_fpSem_fpSem_fp_top v) -/
theorem cv_data_to_word_fp_top_inst_thm (v : fp_top) :
    from_asm_asm_fp (fp_top_inst v) = cv_data_to_word_fp_top_inst (from_fpSem_fpSem_fp_top v) := by replayed

/- HOL4: from_asm_asm_fp (fp_cmp_inst v) = cv_data_to_word_fp_cmp_inst (from_fpSem_fpSem_fp_cmp v) -/
theorem cv_data_to_word_fp_cmp_inst_thm (v : fp_cmp_t) :
    from_asm_asm_fp (fp_cmp_inst v) = cv_data_to_word_fp_cmp_inst (from_fpSem_fpSem_fp_cmp v) := by replayed

/- HOL4: from_asm_asm_fp (fp_bop_inst v) = cv_data_to_word_fp_bop_inst (from_fpSem_fpSem_fp_bop v) -/
theorem cv_data_to_word_fp_bop_inst_thm (v : fp_bop) :
    from_asm_asm_fp (fp_bop_inst v) = cv_data_to_word_fp_bop_inst (from_fpSem_fpSem_fp_bop v) := by replayed

/- HOL4: cv$Num (adjust_var n) = cv_data_to_word_adjust_var (cv$Num n) -/
theorem cv_data_to_word_adjust_var_thm (n : Nat) :
    cv.Num (adjust_var n) = cv_data_to_word_adjust_var (cv.Num n) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) (adjust_sets names) =
  cv_data_to_word_adjust_sets (from_sptree_sptree_spt from_unit names) -/
theorem cv_data_to_word_adjust_sets_thm (names : spt Unit) :
    from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) (adjust_sets names) =
      cv_data_to_word_adjust_sets (from_sptree_sptree_spt from_unit names) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (adjust_set names) =
  cv_data_to_word_adjust_set (from_sptree_sptree_spt from_unit names) -/
theorem cv_data_to_word_adjust_set_thm (names : spt Unit) :
    from_sptree_sptree_spt from_unit (adjust_set names) =
      cv_data_to_word_adjust_set (from_sptree_sptree_spt from_unit names) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (const_enc_aux v) = cv_const_enc_aux (from_closLang_closLang_const v) ∧
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (const_enc_aux_list v) =
  cv_const_enc_aux_list (from_list from_closLang_closLang_const v) -/
theorem cv_const_enc_aux_thm (v : const) :
    ∀ (v_1 : List const),
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (const_enc_aux v) =
          cv_const_enc_aux (from_closLang_closLang_const v) ∧
        from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (const_enc_aux_list v_1) =
          cv_const_enc_aux_list (from_list from_closLang_closLang_const v_1) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (comma_cat_word_to_string x) =
  cv_comma_cat_word_to_string (from_list cv$Num x) -/
theorem cv_comma_cat_word_to_string_thm (x : List Nat) :
    from_list from_mlstring_mlstring_mlstring (comma_cat_word_to_string x) =
      cv_comma_cat_word_to_string (from_list cv.Num x) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (comma_cat_byte_to_string x) =
  cv_comma_cat_byte_to_string (from_list from_word x) -/
theorem cv_comma_cat_byte_to_string_thm (x : List (word (Fin 8))) :
    from_list from_mlstring_mlstring_mlstring (comma_cat_byte_to_string x) =
      cv_comma_cat_byte_to_string (from_list from_word x) := by replayed

/- HOL4: (collect_conses_pre p v ⇒
   from_list from_backend_cv_con_check (collect_conses p v) =
   cv_collect_conses (from_list from_backend_cv_con_check p) (from_ast_ast_exp v)) ∧
  (collect_conses_list_pre p v ⇒
   from_list from_backend_cv_con_check (collect_conses_list p v) =
   cv_collect_conses_list (from_list from_backend_cv_con_check p) (from_list from_ast_ast_exp v)) ∧
  (collect_conses_list2_pre p v ⇒
   from_list from_backend_cv_con_check (collect_conses_list2 p v) =
   cv_collect_conses_list2 (from_list from_backend_cv_con_check p)
     (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v)) ∧
  (collect_conses_list3_pre p v ⇒
   from_list from_backend_cv_con_check (collect_conses_list3 p v) =
   cv_collect_conses_list3 (from_list from_backend_cv_con_check p)
     (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
        v)) -/
theorem cv_collect_conses_thm (p : List con_check) (v : ast.exp) :
    ∀ (v_1 : List ast.exp) (v_2 : List (pat × ast.exp)) (v_3 : List (mlstring × mlstring × ast.exp)),
      (collect_conses_pre p v →
          from_list from_backend_cv_con_check (collect_conses p v) =
            cv_collect_conses (from_list from_backend_cv_con_check p) (from_ast_ast_exp v)) ∧
        (collect_conses_list_pre p v_1 →
            from_list from_backend_cv_con_check (collect_conses_list p v_1) =
              cv_collect_conses_list (from_list from_backend_cv_con_check p) (from_list from_ast_ast_exp v_1)) ∧
          (collect_conses_list2_pre p v_2 →
              from_list from_backend_cv_con_check (collect_conses_list2 p v_2) =
                cv_collect_conses_list2 (from_list from_backend_cv_con_check p)
                  (from_list (from_pair from_ast_ast_pat from_ast_ast_exp) v_2)) ∧
            (collect_conses_list3_pre p v_3 →
              from_list from_backend_cv_con_check (collect_conses_list3 p v_3) =
                cv_collect_conses_list3 (from_list from_backend_cv_con_check p)
                  (from_list
                    (from_pair from_mlstring_mlstring_mlstring
                      (from_pair from_mlstring_mlstring_mlstring from_ast_ast_exp))
                    v_3)) := by replayed

/- HOL4: (closLang_exp_enc_aux_pre v ⇒
   from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux v) =
   cv_closLang_exp_enc_aux (from_closLang_closLang_exp v)) ∧
  (closLang_exp_enc_aux_list_pre v ⇒
   from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux_list v) =
   cv_closLang_exp_enc_aux_list (from_list from_closLang_closLang_exp v)) ∧
  (closLang_exp_enc_aux_list1_pre v ⇒
   from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux_list1 v) =
   cv_closLang_exp_enc_aux_list1 (from_list (from_pair cv$Num from_closLang_closLang_exp) v)) -/
theorem cv_closLang_exp_enc_aux_thm (v : closLang.exp) :
    ∀ (v_1 : List closLang.exp) (v_2 : List (Nat × closLang.exp)),
      (closLang_exp_enc_aux_pre v →
          from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux v) =
            cv_closLang_exp_enc_aux (from_closLang_closLang_exp v)) ∧
        (closLang_exp_enc_aux_list_pre v_1 →
            from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux_list v_1) =
              cv_closLang_exp_enc_aux_list (from_list from_closLang_closLang_exp v_1)) ∧
          (closLang_exp_enc_aux_list1_pre v_2 →
            from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_exp_enc_aux_list1 v_2) =
              cv_closLang_exp_enc_aux_list1 (from_list (from_pair cv.Num from_closLang_closLang_exp) v_2)) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt from_unit)
    (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) v.call_state =
  cv_clos_to_bvl_recordtype.config.seldef.call_state (from_clos_to_bvl_clos_to_bvl_config v) -/
theorem cv_clos_to_bvl_recordtype_config_seldef_call_state_thm (v : clos_to_bvl.config) :
    from_pair (from_sptree_sptree_spt from_unit)
        (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) (clos_to_bvl.config.call_state v) =
      cv_clos_to_bvl_recordtype.config.seldef.call_state (from_clos_to_bvl_clos_to_bvl_config v) := by replayed

/- HOL4: from_sptree_sptree_spt from_clos_known_clos_known_val_approx v.val_approx_spt =
  cv_clos_known_recordtype.config.seldef.val_approx_spt (from_clos_known_clos_known_config v) -/
theorem cv_clos_known_recordtype_config_seldef_val_approx_spt_thm (v : clos_known.config) :
    from_sptree_sptree_spt from_clos_known_clos_known_val_approx (clos_known.config.val_approx_spt v) =
      cv_clos_known_recordtype.config.seldef.val_approx_spt (from_clos_known_clos_known_config v) := by replayed

/- HOL4: cv$Num v.initial_inline_factor =
  cv_clos_known_recordtype.config.seldef.initial_inline_factor (from_clos_known_clos_known_config v) -/
theorem cv_clos_known_recordtype_config_seldef_initial_inline_factor_thm (v : clos_known.config) :
    cv.Num (clos_known.config.initial_inline_factor v) =
      cv_clos_known_recordtype.config.seldef.initial_inline_factor (from_clos_known_clos_known_config v) := by replayed

/- HOL4: check_partial_col'_pre colour v t ft ⇒
  from_option (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
    (check_partial_col' colour v t ft) =
  cv_check_partial_col' (from_sptree_sptree_spt cv$Num colour) (from_list cv$Num v) (from_sptree_sptree_spt from_unit t)
    (from_sptree_sptree_spt from_unit ft) -/
theorem cv_check_partial_col'_thm (colour : spt Nat) (v : List Nat) (t : spt Unit) (ft : spt Unit) :
    check_partial_col'_pre colour v t ft →
      from_option (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
          (check_partial_col' colour v t ft) =
        cv_check_partial_col' (from_sptree_sptree_spt cv.Num colour) (from_list cv.Num v)
          (from_sptree_sptree_spt from_unit t) (from_sptree_sptree_spt from_unit ft) := by replayed

/- HOL4: from_option (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt from_unit)) (check_col' colour t) =
  cv_check_col' (from_sptree_sptree_spt cv$Num colour) (from_sptree_sptree_spt f_a t) -/
theorem cv_check_col'_thm {α : Type} [Nonempty α] (f_a : α → cv) (colour : spt Nat) (t : spt α) :
    from_option (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt from_unit)) (check_col' colour t) =
      cv_check_col' (from_sptree_sptree_spt cv.Num colour) (from_sptree_sptree_spt f_a t) := by replayed

/- HOL4: check_clash_tree'_pre colour v live flive ⇒
  from_option (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
    (check_clash_tree' colour v live flive) =
  cv_check_clash_tree' (from_sptree_sptree_spt cv$Num colour) (from_reg_alloc_reg_alloc_clash_tree v)
    (from_sptree_sptree_spt from_unit live) (from_sptree_sptree_spt from_unit flive) -/
theorem cv_check_clash_tree'_thm (colour : spt Nat) (v : clash_tree) (live : spt Unit) (flive : spt Unit) :
    check_clash_tree'_pre colour v live flive →
      from_option (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
          (check_clash_tree' colour v live flive) =
        cv_check_clash_tree' (from_sptree_sptree_spt cv.Num colour) (from_reg_alloc_reg_alloc_clash_tree v)
          (from_sptree_sptree_spt from_unit live) (from_sptree_sptree_spt from_unit flive) := by replayed

/- HOL4: cv$Num v.next_name3 = cv_bvl_to_bvi_recordtype.config.seldef.next_name3 (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_next_name3_thm (v : bvl_to_bvi.config) :
    cv.Num (bvl_to_bvi.recordtype.config.seldef.next_name3 v) =
      cv_bvl_to_bvi_recordtype.config.seldef.next_name3 (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: cv$Num v.next_name2 = cv_bvl_to_bvi_recordtype.config.seldef.next_name2 (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_next_name2_thm (v : bvl_to_bvi.config) :
    cv.Num (bvl_to_bvi.recordtype.config.seldef.next_name2 v) =
      cv_bvl_to_bvi_recordtype.config.seldef.next_name2 (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: cv$Num v.next_name1 = cv_bvl_to_bvi_recordtype.config.seldef.next_name1 (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_next_name1_thm (v : bvl_to_bvi.config) :
    cv.Num (bvl_to_bvi.recordtype.config.seldef.next_name1 v) =
      cv_bvl_to_bvi_recordtype.config.seldef.next_name1 (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) v.inlines =
  cv_bvl_to_bvi_recordtype.config.seldef.inlines (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_inlines_thm (v : bvl_to_bvi.config) :
    from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) (bvl_to_bvi.recordtype.config.seldef.inlines v) =
      cv_bvl_to_bvi_recordtype.config.seldef.inlines (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) v.bvi_inlines =
  cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines (from_bvl_to_bvi_bvl_to_bvi_config v) -/
theorem cv_bvl_to_bvi_recordtype_config_seldef_bvi_inlines_thm (v : bvl_to_bvi.config) :
    from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) (bvl_to_bvi.recordtype.config.seldef.bvi_inlines v) =
      cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines (from_bvl_to_bvi_bvl_to_bvi_config v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvl_exp_enc_aux v) = cv_bvl_exp_enc_aux (from_bvl_bvl_exp v) ∧
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvl_exp_enc_aux_list v) =
  cv_bvl_exp_enc_aux_list (from_list from_bvl_bvl_exp v) -/
theorem cv_bvl_exp_enc_aux_thm (v : bvl.exp) :
    ∀ (v_1 : List bvl.exp),
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvl_exp_enc_aux v) = cv_bvl_exp_enc_aux (from_bvl_bvl_exp v) ∧
        from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvl_exp_enc_aux_list v_1) =
          cv_bvl_exp_enc_aux_list (from_list from_bvl_bvl_exp v_1) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvi_exp_enc_aux v) = cv_bvi_exp_enc_aux (from_bvi_bvi_exp v) ∧
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvi_exp_enc_aux_list v) =
  cv_bvi_exp_enc_aux_list (from_list from_bvi_bvi_exp v) -/
theorem cv_bvi_exp_enc_aux_thm (v : bvi.exp) :
    ∀ (v_1 : List bvi.exp),
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvi_exp_enc_aux v) = cv_bvi_exp_enc_aux (from_bvi_bvi_exp v) ∧
        from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bvi_exp_enc_aux_list v_1) =
          cv_bvi_exp_enc_aux_list (from_list from_bvi_bvi_exp v_1) := by replayed

/- HOL4: cv$Num (SLICE h l n) = cv_bit_SLICE (cv$Num h) (cv$Num l) (cv$Num n) -/
theorem cv_bit_SLICE_thm (h : Nat) (l : Nat) (n : Nat) :
    cv.Num (SLICE h l n) = cv_bit_SLICE (cv.Num h) (cv.Num l) (cv.Num n) := by replayed

/- HOL4: cv$Num (size v) = cv_balanced_map_size (from_balanced_map_balanced_map_balanced_map f_a f_b v) -/
theorem cv_balanced_map_size_thm {α β : Type} [Nonempty α] [Nonempty β] (v : balanced_map α β) (f_a : α → cv) (f_b : β → cv) :
    cv.Num (size v) = cv_balanced_map_size (from_balanced_map_balanced_map_balanced_map f_a f_b v) := by replayed

/- HOL4: from_balanced_map_balanced_map_balanced_map f_a f_b (balanceR k x v0 v) =
  cv_balanced_map_balanceR (f_a k) (f_b x) (from_balanced_map_balanced_map_balanced_map f_a f_b v0)
    (from_balanced_map_balanced_map_balanced_map f_a f_b v) -/
theorem cv_balanced_map_balanceR_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (k : α) (x : β) (v0 : balanced_map α β) (v : balanced_map α β) :
    from_balanced_map_balanced_map_balanced_map f_a f_b (balanceR k x v0 v) =
      cv_balanced_map_balanceR (f_a k) (f_b x) (from_balanced_map_balanced_map_balanced_map f_a f_b v0)
        (from_balanced_map_balanced_map_balanced_map f_a f_b v) := by replayed

/- HOL4: from_balanced_map_balanced_map_balanced_map f_a f_b (balanceL k x v0 v) =
  cv_balanced_map_balanceL (f_a k) (f_b x) (from_balanced_map_balanced_map_balanced_map f_a f_b v0)
    (from_balanced_map_balanced_map_balanced_map f_a f_b v) -/
theorem cv_balanced_map_balanceL_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (k : α) (x : β) (v0 : balanced_map α β) (v : balanced_map α β) :
    from_balanced_map_balanced_map_balanced_map f_a f_b (balanceL k x v0 v) =
      cv_balanced_map_balanceL (f_a k) (f_b x) (from_balanced_map_balanced_map_balanced_map f_a f_b v0)
        (from_balanced_map_balanced_map_balanced_map f_a f_b v) := by replayed

/- HOL4: from_backend_backend_config (set_oracle c oracle) =
  cv_backend_set_oracle (from_backend_backend_config c) (from_list (from_option (from_sptree_sptree_spt cv$Num)) oracle) -/
theorem cv_backend_set_oracle_thm (c : backend.config) (oracle : List (Option (spt Nat))) :
    from_backend_backend_config (set_oracle c oracle) =
      cv_backend_set_oracle (from_backend_backend_config c)
        (from_list (from_option (from_sptree_sptree_spt cv.Num)) oracle) := by replayed

/- HOL4: from_word_to_word_word_to_word_config v.word_to_word_conf =
  cv_backend_recordtype.config.seldef.word_to_word_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_word_to_word_conf_thm (v : backend.config) :
    from_word_to_word_word_to_word_config (backend.config.word_to_word_conf v) =
      cv_backend_recordtype.config.seldef.word_to_word_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_word_to_stack_word_to_stack_config v.word_conf =
  cv_backend_recordtype.config.seldef.word_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_word_conf_thm (v : backend.config) :
    from_word_to_stack_word_to_stack_config (backend.config.word_conf v) =
      cv_backend_recordtype.config.seldef.word_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_presLang_presLang_tap_config v.tap_conf =
  cv_backend_recordtype.config.seldef.tap_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_tap_conf_thm (v : backend.config) :
    from_presLang_presLang_tap_config (backend.config.tap_conf v) =
      cv_backend_recordtype.config.seldef.tap_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) v.symbols =
  cv_backend_recordtype.config.seldef.symbols (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_symbols_thm (v : backend.config) :
    from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) (backend.config.symbols v) =
      cv_backend_recordtype.config.seldef.symbols (from_backend_backend_config v) := by replayed

/- HOL4: from_stack_to_lab_stack_to_lab_config v.stack_conf =
  cv_backend_recordtype.config.seldef.stack_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_stack_conf_thm (v : backend.config) :
    from_stack_to_lab_stack_to_lab_config (backend.config.stack_conf v) =
      cv_backend_recordtype.config.seldef.stack_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_lab_to_target_lab_to_target_config v.lab_conf =
  cv_backend_recordtype.config.seldef.lab_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_lab_conf_thm (v : backend.config) :
    from_lab_to_target_lab_to_target_config (backend.config.lab_conf v) =
      cv_backend_recordtype.config.seldef.lab_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring v.exported =
  cv_backend_recordtype.config.seldef.exported (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_exported_thm (v : backend.config) :
    from_list from_mlstring_mlstring_mlstring (backend.config.exported v) =
      cv_backend_recordtype.config.seldef.exported (from_backend_backend_config v) := by replayed

/- HOL4: from_data_to_word_data_to_word_config v.data_conf =
  cv_backend_recordtype.config.seldef.data_conf (from_backend_backend_config v) -/
theorem cv_backend_recordtype_config_seldef_data_conf_thm (v : backend.config) :
    from_data_to_word_data_to_word_config (backend.config.data_conf v) =
      cv_backend_recordtype.config.seldef.data_conf (from_backend_backend_config v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (ffinames_to_string_list v) =
  cv_backend_ffinames_to_string_list (from_list from_ffi_ffi_ffiname v) -/
theorem cv_backend_ffinames_to_string_list_thm (v : List ffiname) :
    from_list from_mlstring_mlstring_mlstring (ffinames_to_string_list v) =
      cv_backend_ffinames_to_string_list (from_list from_ffi_ffi_ffiname v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (word_to_word_config_enc x) =
  cv_backend_enc_dec_word_to_word_config_enc (from_word_to_word_word_to_word_config x) -/
theorem cv_backend_enc_dec_word_to_word_config_enc_thm (x : word_to_word.config) :
    from_misc_misc_app_list cv.Num (word_to_word_config_enc x) =
      cv_backend_enc_dec_word_to_word_config_enc (from_word_to_word_word_to_word_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (word_to_stack_config_enc x) =
  cv_backend_enc_dec_word_to_stack_config_enc (from_word_to_stack_word_to_stack_config x) -/
theorem cv_backend_enc_dec_word_to_stack_config_enc_thm (x : word_to_stack.config) :
    from_misc_misc_app_list cv.Num (word_to_stack_config_enc x) =
      cv_backend_enc_dec_word_to_stack_config_enc (from_word_to_stack_word_to_stack_config x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (word8_enc' n) = cv_backend_enc_dec_word8_enc' (from_word n) -/
theorem cv_backend_enc_dec_word8_enc'_thm (n : word (Fin 8)) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (word8_enc' n) = cv_backend_enc_dec_word8_enc' (from_word n) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (stack_to_lab_config_enc x) =
  cv_backend_enc_dec_stack_to_lab_config_enc (from_stack_to_lab_stack_to_lab_config x) -/
theorem cv_backend_enc_dec_stack_to_lab_config_enc_thm (x : stack_to_lab.config) :
    from_misc_misc_app_list cv.Num (stack_to_lab_config_enc x) =
      cv_backend_enc_dec_stack_to_lab_config_enc (from_stack_to_lab_stack_to_lab_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (source_to_flat_var_name_enc arg) =
  cv_backend_enc_dec_source_to_flat_var_name_enc (from_source_to_flat_source_to_flat_var_name arg) -/
theorem cv_backend_enc_dec_source_to_flat_var_name_enc_thm (arg : var_name) :
    from_misc_misc_app_list cv.Num (source_to_flat_var_name_enc arg) =
      cv_backend_enc_dec_source_to_flat_var_name_enc (from_source_to_flat_source_to_flat_var_name arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (source_to_flat_var_name_enc' v) =
  cv_backend_enc_dec_source_to_flat_var_name_enc' (from_source_to_flat_source_to_flat_var_name v) -/
theorem cv_backend_enc_dec_source_to_flat_var_name_enc'_thm (v : var_name) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (source_to_flat_var_name_enc' v) =
      cv_backend_enc_dec_source_to_flat_var_name_enc' (from_source_to_flat_source_to_flat_var_name v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (source_to_flat_next_indices_enc x) =
  cv_backend_enc_dec_source_to_flat_next_indices_enc (from_source_to_flat_source_to_flat_next_indices x) -/
theorem cv_backend_enc_dec_source_to_flat_next_indices_enc_thm (x : next_indices) :
    from_misc_misc_app_list cv.Num (source_to_flat_next_indices_enc x) =
      cv_backend_enc_dec_source_to_flat_next_indices_enc (from_source_to_flat_source_to_flat_next_indices x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (source_to_flat_glob_info_enc' v) =
  cv_backend_enc_dec_source_to_flat_glob_info_enc' (from_source_to_flat_source_to_flat_glob_info v) -/
theorem cv_backend_enc_dec_source_to_flat_glob_info_enc'_thm (v : glob_info) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (source_to_flat_glob_info_enc' v) =
      cv_backend_enc_dec_source_to_flat_glob_info_enc' (from_source_to_flat_source_to_flat_glob_info v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (source_to_flat_environment_store_enc x) =
  cv_backend_enc_dec_source_to_flat_environment_store_enc (from_source_to_flat_source_to_flat_environment_store x) -/
theorem cv_backend_enc_dec_source_to_flat_environment_store_enc_thm (x : environment_store) :
    from_misc_misc_app_list cv.Num (source_to_flat_environment_store_enc x) =
      cv_backend_enc_dec_source_to_flat_environment_store_enc (from_source_to_flat_source_to_flat_environment_store x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (source_to_flat_environment_enc x) =
  cv_backend_enc_dec_source_to_flat_environment_enc (from_source_to_flat_source_to_flat_environment x) -/
theorem cv_backend_enc_dec_source_to_flat_environment_enc_thm (x : environment) :
    from_misc_misc_app_list cv.Num (source_to_flat_environment_enc x) =
      cv_backend_enc_dec_source_to_flat_environment_enc (from_source_to_flat_source_to_flat_environment x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (source_to_flat_config_enc x) =
  cv_backend_enc_dec_source_to_flat_config_enc (from_source_to_flat_source_to_flat_config x) -/
theorem cv_backend_enc_dec_source_to_flat_config_enc_thm (x : source_to_flat.config) :
    from_misc_misc_app_list cv.Num (source_to_flat_config_enc x) =
      cv_backend_enc_dec_source_to_flat_config_enc (from_source_to_flat_source_to_flat_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (presLang_tap_config_enc arg) =
  cv_backend_enc_dec_presLang_tap_config_enc (from_presLang_presLang_tap_config arg) -/
theorem cv_backend_enc_dec_presLang_tap_config_enc_thm (arg : tap_config) :
    from_misc_misc_app_list cv.Num (presLang_tap_config_enc arg) =
      cv_backend_enc_dec_presLang_tap_config_enc (from_presLang_presLang_tap_config arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (presLang_tap_config_enc' v) =
  cv_backend_enc_dec_presLang_tap_config_enc' (from_presLang_presLang_tap_config v) -/
theorem cv_backend_enc_dec_presLang_tap_config_enc'_thm (v : tap_config) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (presLang_tap_config_enc' v) =
      cv_backend_enc_dec_presLang_tap_config_enc' (from_presLang_presLang_tap_config v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (mlstring_enc' v) =
  cv_backend_enc_dec_mlstring_enc' (from_mlstring_mlstring_mlstring v) -/
theorem cv_backend_enc_dec_mlstring_enc'_thm (v : mlstring) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (mlstring_enc' v) =
      cv_backend_enc_dec_mlstring_enc' (from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (lab_to_target_shmem_info_num_enc x) =
  cv_backend_enc_dec_lab_to_target_shmem_info_num_enc (from_lab_to_target_lab_to_target_shmem_info_num x) -/
theorem cv_backend_enc_dec_lab_to_target_shmem_info_num_enc_thm (x : shmem_info_num) :
    from_misc_misc_app_list cv.Num (lab_to_target_shmem_info_num_enc x) =
      cv_backend_enc_dec_lab_to_target_shmem_info_num_enc (from_lab_to_target_lab_to_target_shmem_info_num x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (lab_to_target_config_enc x) =
  cv_backend_enc_dec_lab_to_target_config_enc (from_lab_to_target_lab_to_target_config x) -/
theorem cv_backend_enc_dec_lab_to_target_config_enc_thm (x : lab_to_target.config) :
    from_misc_misc_app_list cv.Num (lab_to_target_config_enc x) =
      cv_backend_enc_dec_lab_to_target_config_enc (from_lab_to_target_lab_to_target_config x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_uop_enc' v) =
  cv_backend_enc_dec_fpSem_fp_uop_enc' (from_fpSem_fpSem_fp_uop v) -/
theorem cv_backend_enc_dec_fpSem_fp_uop_enc'_thm (v : fp_uop) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_uop_enc' v) =
      cv_backend_enc_dec_fpSem_fp_uop_enc' (from_fpSem_fpSem_fp_uop v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_top_enc' v) =
  cv_backend_enc_dec_fpSem_fp_top_enc' (from_fpSem_fpSem_fp_top v) -/
theorem cv_backend_enc_dec_fpSem_fp_top_enc'_thm (v : fp_top) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_top_enc' v) =
      cv_backend_enc_dec_fpSem_fp_top_enc' (from_fpSem_fpSem_fp_top v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_cmp_enc' v) =
  cv_backend_enc_dec_fpSem_fp_cmp_enc' (from_fpSem_fpSem_fp_cmp v) -/
theorem cv_backend_enc_dec_fpSem_fp_cmp_enc'_thm (v : fp_cmp_t) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_cmp_enc' v) =
      cv_backend_enc_dec_fpSem_fp_cmp_enc' (from_fpSem_fpSem_fp_cmp v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_bop_enc' v) =
  cv_backend_enc_dec_fpSem_fp_bop_enc' (from_fpSem_fpSem_fp_bop v) -/
theorem cv_backend_enc_dec_fpSem_fp_bop_enc'_thm (v : fp_bop) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (fpSem_fp_bop_enc' v) =
      cv_backend_enc_dec_fpSem_fp_bop_enc' (from_fpSem_fpSem_fp_bop v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (flat_pattern_config_enc x) =
  cv_backend_enc_dec_flat_pattern_config_enc (from_flat_pattern_flat_pattern_config x) -/
theorem cv_backend_enc_dec_flat_pattern_config_enc_thm (x : flat_pattern.config) :
    from_misc_misc_app_list cv.Num (flat_pattern_config_enc x) =
      cv_backend_enc_dec_flat_pattern_config_enc (from_flat_pattern_flat_pattern_config x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ffi_shmem_op_enc' v) =
  cv_backend_enc_dec_ffi_shmem_op_enc' (from_ffi_ffi_shmem_op v) -/
theorem cv_backend_enc_dec_ffi_shmem_op_enc'_thm (v : shmem_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ffi_shmem_op_enc' v) =
      cv_backend_enc_dec_ffi_shmem_op_enc' (from_ffi_ffi_shmem_op v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (ffi_ffiname_enc arg) = cv_backend_enc_dec_ffi_ffiname_enc (from_ffi_ffi_ffiname arg) -/
theorem cv_backend_enc_dec_ffi_ffiname_enc_thm (arg : ffiname) :
    from_misc_misc_app_list cv.Num (ffi_ffiname_enc arg) = cv_backend_enc_dec_ffi_ffiname_enc (from_ffi_ffi_ffiname arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ffi_ffiname_enc' v) =
  cv_backend_enc_dec_ffi_ffiname_enc' (from_ffi_ffi_ffiname v) -/
theorem cv_backend_enc_dec_ffi_ffiname_enc'_thm (v : ffiname) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ffi_ffiname_enc' v) =
      cv_backend_enc_dec_ffi_ffiname_enc' (from_ffi_ffi_ffiname v) := by replayed

/- HOL4: from_list from_char (encode_backend_config c) =
  cv_backend_enc_dec_encode_backend_config (from_backend_backend_config c) -/
theorem cv_backend_enc_dec_encode_backend_config_thm (c : backend.config) :
    from_list from_char (encode_backend_config c) =
      cv_backend_enc_dec_encode_backend_config (from_backend_backend_config c) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (data_to_word_gc_kind_enc arg) =
  cv_backend_enc_dec_data_to_word_gc_kind_enc (from_data_to_word_data_to_word_gc_kind arg) -/
theorem cv_backend_enc_dec_data_to_word_gc_kind_enc_thm (arg : gc_kind) :
    from_misc_misc_app_list cv.Num (data_to_word_gc_kind_enc arg) =
      cv_backend_enc_dec_data_to_word_gc_kind_enc (from_data_to_word_data_to_word_gc_kind arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (data_to_word_gc_kind_enc' v) =
  cv_backend_enc_dec_data_to_word_gc_kind_enc' (from_data_to_word_data_to_word_gc_kind v) -/
theorem cv_backend_enc_dec_data_to_word_gc_kind_enc'_thm (v : gc_kind) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (data_to_word_gc_kind_enc' v) =
      cv_backend_enc_dec_data_to_word_gc_kind_enc' (from_data_to_word_data_to_word_gc_kind v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (data_to_word_config_enc x) =
  cv_backend_enc_dec_data_to_word_config_enc (from_data_to_word_data_to_word_config x) -/
theorem cv_backend_enc_dec_data_to_word_config_enc_thm (x : data_to_word.config) :
    from_misc_misc_app_list cv.Num (data_to_word_config_enc x) =
      cv_backend_enc_dec_data_to_word_config_enc (from_data_to_word_data_to_word_config x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_word_op_enc' v) =
  cv_backend_enc_dec_closLang_word_op_enc' (from_closLang_closLang_word_op v) -/
theorem cv_backend_enc_dec_closLang_word_op_enc'_thm (v : word_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_word_op_enc' v) =
      cv_backend_enc_dec_closLang_word_op_enc' (from_closLang_closLang_word_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_op_enc' v) =
  cv_backend_enc_dec_closLang_op_enc' (from_closLang_closLang_op v) -/
theorem cv_backend_enc_dec_closLang_op_enc'_thm (v : closLang.op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_op_enc' v) =
      cv_backend_enc_dec_closLang_op_enc' (from_closLang_closLang_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_mem_op_enc' v) =
  cv_backend_enc_dec_closLang_mem_op_enc' (from_closLang_closLang_mem_op v) -/
theorem cv_backend_enc_dec_closLang_mem_op_enc'_thm (v : mem_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_mem_op_enc' v) =
      cv_backend_enc_dec_closLang_mem_op_enc' (from_closLang_closLang_mem_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_int_op_enc' v) =
  cv_backend_enc_dec_closLang_int_op_enc' (from_closLang_closLang_int_op v) -/
theorem cv_backend_enc_dec_closLang_int_op_enc'_thm (v : int_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_int_op_enc' v) =
      cv_backend_enc_dec_closLang_int_op_enc' (from_closLang_closLang_int_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_glob_op_enc' v) =
  cv_backend_enc_dec_closLang_glob_op_enc' (from_closLang_closLang_glob_op v) -/
theorem cv_backend_enc_dec_closLang_glob_op_enc'_thm (v : glob_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_glob_op_enc' v) =
      cv_backend_enc_dec_closLang_glob_op_enc' (from_closLang_closLang_glob_op v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (closLang_exp_enc arg) =
  cv_backend_enc_dec_closLang_exp_enc (from_closLang_closLang_exp arg) -/
theorem cv_backend_enc_dec_closLang_exp_enc_thm (arg : closLang.exp) :
    from_misc_misc_app_list cv.Num (closLang_exp_enc arg) =
      cv_backend_enc_dec_closLang_exp_enc (from_closLang_closLang_exp arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_const_part_enc' v) =
  cv_backend_enc_dec_closLang_const_part_enc' (from_closLang_closLang_const_part v) -/
theorem cv_backend_enc_dec_closLang_const_part_enc'_thm (v : const_part) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_const_part_enc' v) =
      cv_backend_enc_dec_closLang_const_part_enc' (from_closLang_closLang_const_part v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_block_op_enc' v) =
  cv_backend_enc_dec_closLang_block_op_enc' (from_closLang_closLang_block_op v) -/
theorem cv_backend_enc_dec_closLang_block_op_enc'_thm (v : block_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (closLang_block_op_enc' v) =
      cv_backend_enc_dec_closLang_block_op_enc' (from_closLang_closLang_block_op v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (clos_to_bvl_config_enc x) =
  cv_backend_enc_dec_clos_to_bvl_config_enc (from_clos_to_bvl_clos_to_bvl_config x) -/
theorem cv_backend_enc_dec_clos_to_bvl_config_enc_thm (x : clos_to_bvl.config) :
    from_misc_misc_app_list cv.Num (clos_to_bvl_config_enc x) =
      cv_backend_enc_dec_clos_to_bvl_config_enc (from_clos_to_bvl_clos_to_bvl_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (clos_known_val_approx_enc arg) =
  cv_backend_enc_dec_clos_known_val_approx_enc (from_clos_known_clos_known_val_approx arg) -/
theorem cv_backend_enc_dec_clos_known_val_approx_enc_thm (arg : val_approx) :
    from_misc_misc_app_list cv.Num (clos_known_val_approx_enc arg) =
      cv_backend_enc_dec_clos_known_val_approx_enc (from_clos_known_clos_known_val_approx arg) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (clos_known_config_enc x) =
  cv_backend_enc_dec_clos_known_config_enc (from_clos_known_clos_known_config x) -/
theorem cv_backend_enc_dec_clos_known_config_enc_thm (x : clos_known.config) :
    from_misc_misc_app_list cv.Num (clos_known_config_enc x) =
      cv_backend_enc_dec_clos_known_config_enc (from_clos_known_clos_known_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (bvl_to_bvi_config_enc x) =
  cv_backend_enc_dec_bvl_to_bvi_config_enc (from_bvl_to_bvi_bvl_to_bvi_config x) -/
theorem cv_backend_enc_dec_bvl_to_bvi_config_enc_thm (x : bvl_to_bvi.config) :
    from_misc_misc_app_list cv.Num (bvl_to_bvi_config_enc x) =
      cv_backend_enc_dec_bvl_to_bvi_config_enc (from_bvl_to_bvi_bvl_to_bvi_config x) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (bvl_exp_enc arg) = cv_backend_enc_dec_bvl_exp_enc (from_bvl_bvl_exp arg) -/
theorem cv_backend_enc_dec_bvl_exp_enc_thm (arg : bvl.exp) :
    from_misc_misc_app_list cv.Num (bvl_exp_enc arg) = cv_backend_enc_dec_bvl_exp_enc (from_bvl_bvl_exp arg) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (bvi_exp_enc arg) = cv_backend_enc_dec_bvi_exp_enc (from_bvi_bvi_exp arg) -/
theorem cv_backend_enc_dec_bvi_exp_enc_thm (arg : bvi.exp) :
    from_misc_misc_app_list cv.Num (bvi_exp_enc arg) = cv_backend_enc_dec_bvi_exp_enc (from_bvi_bvi_exp arg) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (backend_config_enc x) =
  cv_backend_enc_dec_backend_config_enc (from_backend_backend_config x) -/
theorem cv_backend_enc_dec_backend_config_enc_thm (x : backend.config) :
    from_misc_misc_app_list cv.Num (backend_config_enc x) =
      cv_backend_enc_dec_backend_config_enc (from_backend_backend_config x) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_tra_enc' v) =
  cv_backend_enc_dec_backend_common_tra_enc' (from_backend_common_backend_common_tra v) -/
theorem cv_backend_enc_dec_backend_common_tra_enc'_thm (v : tra) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_tra_enc' v) =
      cv_backend_enc_dec_backend_common_tra_enc' (from_backend_common_backend_common_tra v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_smallnum_op_enc' v) =
  cv_backend_enc_dec_backend_common_smallnum_op_enc' (from_backend_common_backend_common_smallnum_op v) -/
theorem cv_backend_enc_dec_backend_common_smallnum_op_enc'_thm (v : smallnum_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_smallnum_op_enc' v) =
      cv_backend_enc_dec_backend_common_smallnum_op_enc' (from_backend_common_backend_common_smallnum_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_opw_enc' v) =
  cv_backend_enc_dec_backend_common_opw_enc' (from_backend_common_backend_common_opw v) -/
theorem cv_backend_enc_dec_backend_common_opw_enc'_thm (v : opw) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (backend_common_opw_enc' v) =
      cv_backend_enc_dec_backend_common_opw_enc' (from_backend_common_backend_common_opw v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_word_size_enc' v) =
  cv_backend_enc_dec_ast_word_size_enc' (from_ast_ast_word_size v) -/
theorem cv_backend_enc_dec_ast_word_size_enc'_thm (v : word_size) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_word_size_enc' v) =
      cv_backend_enc_dec_ast_word_size_enc' (from_ast_ast_word_size v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_thunk_op_enc' v) =
  cv_backend_enc_dec_ast_thunk_op_enc' (from_ast_ast_thunk_op v) -/
theorem cv_backend_enc_dec_ast_thunk_op_enc'_thm (v : thunk_op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_thunk_op_enc' v) =
      cv_backend_enc_dec_ast_thunk_op_enc' (from_ast_ast_thunk_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_thunk_mode_enc' v) =
  cv_backend_enc_dec_ast_thunk_mode_enc' (from_ast_ast_thunk_mode v) -/
theorem cv_backend_enc_dec_ast_thunk_mode_enc'_thm (v : thunk_mode) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_thunk_mode_enc' v) =
      cv_backend_enc_dec_ast_thunk_mode_enc' (from_ast_ast_thunk_mode v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_test_enc' v) =
  cv_backend_enc_dec_ast_test_enc' (from_ast_ast_test v) -/
theorem cv_backend_enc_dec_ast_test_enc'_thm (v : test) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_test_enc' v) =
      cv_backend_enc_dec_ast_test_enc' (from_ast_ast_test v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_shift_enc' v) =
  cv_backend_enc_dec_ast_shift_enc' (from_ast_ast_shift v) -/
theorem cv_backend_enc_dec_ast_shift_enc'_thm (v : shift) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_shift_enc' v) =
      cv_backend_enc_dec_ast_shift_enc' (from_ast_ast_shift v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_prim_type_enc' v) =
  cv_backend_enc_dec_ast_prim_type_enc' (from_ast_ast_prim_type v) -/
theorem cv_backend_enc_dec_ast_prim_type_enc'_thm (v : prim_type) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_prim_type_enc' v) =
      cv_backend_enc_dec_ast_prim_type_enc' (from_ast_ast_prim_type v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_opb_enc' v) =
  cv_backend_enc_dec_ast_opb_enc' (from_ast_ast_opb v) -/
theorem cv_backend_enc_dec_ast_opb_enc'_thm (v : opb) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_opb_enc' v) =
      cv_backend_enc_dec_ast_opb_enc' (from_ast_ast_opb v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_op_enc' v) = cv_backend_enc_dec_ast_op_enc' (from_ast_ast_op v) -/
theorem cv_backend_enc_dec_ast_op_enc'_thm (v : ast.op) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_op_enc' v) = cv_backend_enc_dec_ast_op_enc' (from_ast_ast_op v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_lit_enc' v) =
  cv_backend_enc_dec_ast_lit_enc' (from_ast_ast_lit v) -/
theorem cv_backend_enc_dec_ast_lit_enc'_thm (v : ast.lit) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_lit_enc' v) =
      cv_backend_enc_dec_ast_lit_enc' (from_ast_ast_lit v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_div_round_enc' v) =
  cv_backend_enc_dec_ast_div_round_enc' (from_ast_ast_div_round v) -/
theorem cv_backend_enc_dec_ast_div_round_enc'_thm (v : div_round) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_div_round_enc' v) =
      cv_backend_enc_dec_ast_div_round_enc' (from_ast_ast_div_round v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_arith_enc' v) =
  cv_backend_enc_dec_ast_arith_enc' (from_ast_ast_arith v) -/
theorem cv_backend_enc_dec_ast_arith_enc'_thm (v : ast.arith) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (ast_arith_enc' v) =
      cv_backend_enc_dec_ast_arith_enc' (from_ast_ast_arith v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (asm_arch_width_enc arg) =
  cv_backend_enc_dec_asm_arch_width_enc (from_asm_asm_arch_width arg) -/
theorem cv_backend_enc_dec_asm_arch_width_enc_thm (arg : arch_width) :
    from_misc_misc_app_list cv.Num (asm_arch_width_enc arg) =
      cv_backend_enc_dec_asm_arch_width_enc (from_asm_asm_arch_width arg) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (asm_arch_width_enc' v) =
  cv_backend_enc_dec_asm_arch_width_enc' (from_asm_asm_arch_width v) -/
theorem cv_backend_enc_dec_asm_arch_width_enc'_thm (v : arch_width) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (asm_arch_width_enc' v) =
      cv_backend_enc_dec_asm_arch_width_enc' (from_asm_asm_arch_width v) := by replayed

/- HOL4: from_option
    (from_pair (from_list from_word)
       (from_pair cv$Num
          (from_pair (from_list cv$Num)
             (from_pair cv$Num
                (from_pair (from_list from_mlstring_mlstring_mlstring)
                   (from_pair cv$Num
                      (from_pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)))
                         (from_list from_char)))))))) (attach_bitmaps c data v) =
  cv_backend_asm_attach_bitmaps (from_backend_backend_config c) (from_list cv$Num data)
    (from_option (from_pair (from_list from_word) from_lab_to_target_lab_to_target_config) v) -/
theorem cv_backend_asm_attach_bitmaps_thm (c : backend.config) (data : List Nat) (v : Option (List (word (Fin 8)) × lab_to_target.config)) :
    from_option
        (from_pair (from_list from_word)
          (from_pair cv.Num
            (from_pair (from_list cv.Num)
              (from_pair cv.Num
                (from_pair (from_list from_mlstring_mlstring_mlstring)
                  (from_pair cv.Num
                    (from_pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)))
                      (from_list from_char))))))))
        (attach_bitmaps c data v) =
      cv_backend_asm_attach_bitmaps (from_backend_backend_config c) (from_list cv.Num data)
        (from_option (from_pair (from_list from_word) from_lab_to_target_lab_to_target_config) v) := by replayed

/- HOL4: asm_offset_ok_pre a offset i ⇒
  b2c (offset_ok a offset i) = cv_asm_offset_ok (cv$Num a) (from_pair from_int from_int offset) (from_int i) -/
theorem cv_asm_offset_ok_thm (a : Nat) (offset : Int × Int) (i : Int) :
    asm_offset_ok_pre a offset i →
      b2c (offset_ok a offset i) = cv_asm_offset_ok (cv.Num a) (from_pair from_int from_int offset) (from_int i) := by replayed

/- HOL4: b2c (int_offset_ok offset w) = cv_asm_int_offset_ok (from_pair from_int from_int offset) (from_int w) -/
theorem cv_asm_int_offset_ok_thm (offset : Int × Int) (w : Int) :
    b2c (int_offset_ok offset w) = cv_asm_int_offset_ok (from_pair from_int from_int offset) (from_int w) := by replayed

/- HOL4: cv$Num (arch_width_bits v) = cv_asm_arch_width_bits (from_asm_asm_arch_width v) -/
theorem cv_asm_arch_width_bits_thm (v : arch_width) :
    cv.Num (arch_width_bits v) = cv_asm_arch_width_bits (from_asm_asm_arch_width v) := by replayed

/- HOL4: cv$Num (arch_shift v) = cv_asm_arch_shift (from_asm_asm_arch_width v) -/
theorem cv_asm_arch_shift_thm (v : arch_width) :
    cv.Num (arch_shift v) = cv_asm_arch_shift (from_asm_asm_arch_width v) := by replayed

/- HOL4: cv$Num (arch_bytes v) = cv_asm_arch_bytes (from_asm_asm_arch_width v) -/
theorem cv_asm_arch_bytes_thm (v : arch_width) :
    cv.Num (arch_bytes v) = cv_asm_arch_bytes (from_asm_asm_arch_width v) := by replayed

/- HOL4: cv$Num (DIV2 n) = cv_arithmetic_DIV2 (cv$Num n) -/
theorem cv_arithmetic_DIV2_thm (n : Nat) : cv.Num (DIV2 n) = cv_arithmetic_DIV2 (cv.Num n) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) (apply_nummaps_key' colour names) =
  cv_apply_nummaps_key' (from_sptree_sptree_spt cv$Num colour)
    (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) names) -/
theorem cv_apply_nummaps_key'_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) (colour : spt Nat) (names : spt α × spt β) :
    from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) (apply_nummaps_key' colour names) =
      cv_apply_nummaps_key' (from_sptree_sptree_spt cv.Num colour)
        (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_b) names) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (apply_nummap_key' colour names) =
  cv_apply_nummap_key' (from_sptree_sptree_spt cv$Num colour) (from_sptree_sptree_spt f_a names) -/
theorem cv_apply_nummap_key'_thm {α : Type} [Nonempty α] (f_a : α → cv) (colour : spt Nat) (names : spt α) :
    from_sptree_sptree_spt f_a (apply_nummap_key' colour names) =
      cv_apply_nummap_key' (from_sptree_sptree_spt cv.Num colour) (from_sptree_sptree_spt f_a names) := by replayed

/- HOL4: from_list cv$Num (adjust_vars v) = cv_adjust_vars (from_list cv$Num v) -/
theorem cv_adjust_vars_thm (v : List Nat) :
    from_list cv.Num (adjust_vars v) = cv_adjust_vars (from_list cv.Num v) := by replayed

end backend_cv
