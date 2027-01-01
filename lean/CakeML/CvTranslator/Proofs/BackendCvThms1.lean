import CakeML.Replay.ReplayedKernel
import CakeML.Replay.ReplayedKernel
import CakeML.Replay.ReplayedKernel
import CakeML.Replay.ReplayedKernel
import CakeML.Replay.ReplayedKernel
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

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) x_v) =
  cv_sum_enc_list_enc_prod_enc_num_ (from_sum (from_list (from_pair cv$Num cv$Num)) (from_sptree_sptree_spt cv$Num) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__ho (x_v : List (Nat × Nat) ⊕ spt Nat) :
    True →
      from_misc_misc_app_list cv.Num (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) x_v) =
        cv_sum_enc_list_enc_prod_enc_num_
          (from_sum (from_list (from_pair cv.Num cv.Num)) (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc (list_enc (prod_enc num_enc clos_known_val_approx_enc)) (spt_enc'' clos_known_val_approx_enc) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__8
    (from_sum (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx))
       (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__8_ho (x_v : List (Nat × val_approx) ⊕ spt val_approx) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc (list_enc (prod_enc num_enc clos_known_val_approx_enc)) (spt_enc'' clos_known_val_approx_enc) x_v) =
        cv_sum_enc_list_enc_prod_enc_num__8
          (from_sum (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx))
            (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__7
    (from_sum (from_list (from_pair cv$Num from_unit)) (from_sptree_sptree_spt from_unit) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__7_ho (x_v : List (Nat × Unit) ⊕ spt Unit) :
    True →
      from_misc_misc_app_list cv.Num (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) x_v) =
        cv_sum_enc_list_enc_prod_enc_num__7
          (from_sum (from_list (from_pair cv.Num from_unit)) (from_sptree_sptree_spt from_unit) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc))) (spt_enc'' (prod_enc num_enc bvl_exp_enc)) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__6
    (from_sum (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)))
       (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp)) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__6_ho (x_v : List (Nat × Nat × bvl.exp) ⊕ spt (Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc))) (spt_enc'' (prod_enc num_enc bvl_exp_enc))
            x_v) =
        cv_sum_enc_list_enc_prod_enc_num__6
          (from_sum (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)))
            (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc))) (spt_enc'' (prod_enc num_enc bvi_exp_enc)) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__5
    (from_sum (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)))
       (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp)) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__5_ho (x_v : List (Nat × Nat × bvi.exp) ⊕ spt (Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc))) (spt_enc'' (prod_enc num_enc bvi_exp_enc))
            x_v) =
        cv_sum_enc_list_enc_prod_enc_num__5
          (from_sum (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)))
            (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__4
    (from_sum (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment))
       (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__4_ho (x_v : List (Nat × environment) ⊕ spt environment) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc)
            x_v) =
        cv_sum_enc_list_enc_prod_enc_num__4
          (from_sum (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment))
            (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc
       (list_enc
          (prod_enc num_enc
             (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))))
       (spt_enc''
          (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
             (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__3
    (from_sum (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)))
       (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__3_ho (x_v : List (Nat × spt environment) ⊕ spt (spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc
            (list_enc
              (prod_enc num_enc
                (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                    (spt_enc'' source_to_flat_environment_enc) ∘
                  fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)))
            (spt_enc''
              (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                  (spt_enc'' source_to_flat_environment_enc) ∘
                fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
            x_v) =
        cv_sum_enc_list_enc_prod_enc_num__3
          (from_sum (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)))
            (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (sum_enc
       (list_enc
          (prod_enc num_enc
             (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
              (λv0. if wf v0 then INL (toAList v0) else INR v0))))
       (spt_enc''
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
           (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v) =
  cv_sum_enc_list_enc_prod_enc_num__2
    (from_sum (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)))
       (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num)) x_v) -/
theorem sum_enc_list_enc_prod_enc_num__2_ho (x_v : List (Nat × spt Nat) ⊕ spt (spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (sum_enc
            (list_enc
              (prod_enc num_enc
                (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
                  if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)))
            (spt_enc''
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
                if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
            x_v) =
        cv_sum_enc_list_enc_prod_enc_num__2
          (from_sum (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)))
            (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc' unit_enc x_v) = cv_spt_enc'_unit_enc (from_sptree_sptree_spt from_unit x_v) -/
theorem spt_enc'_unit_enc_ho (x_v : spt Unit) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc' unit_enc x_v) = cv_spt_enc'_unit_enc (from_sptree_sptree_spt from_unit x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc' source_to_flat_environment_enc x_v) =
  cv_spt_enc'_source_to_flat_enviro (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_v) -/
theorem spt_enc'_source_to_flat_enviro_ho (x_v : spt environment) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc' source_to_flat_environment_enc x_v) =
        cv_spt_enc'_source_to_flat_enviro (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc' (prod_enc num_enc bvl_exp_enc) x_v) =
  cv_spt_enc'_prod_enc_num_enc_bvl_ (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) x_v) -/
theorem spt_enc'_prod_enc_num_enc_bvl__ho (x_v : spt (Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc' (prod_enc num_enc bvl_exp_enc) x_v) =
        cv_spt_enc'_prod_enc_num_enc_bvl_ (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc' (prod_enc num_enc bvi_exp_enc) x_v) =
  cv_spt_enc'_prod_enc_num_enc_bvi_ (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) x_v) -/
theorem spt_enc'_prod_enc_num_enc_bvi__ho (x_v : spt (Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc' (prod_enc num_enc bvi_exp_enc) x_v) =
        cv_spt_enc'_prod_enc_num_enc_bvi_ (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (spt_enc'
       (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
        (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v) =
  cv_spt_enc'_o_sum_enc_list_enc_pr (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) x_v) -/
theorem spt_enc'_o_sum_enc_list_enc_pr_ho (x_v : spt (spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (spt_enc'
            (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
              if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
            x_v) =
        cv_spt_enc'_o_sum_enc_list_enc_pr (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (spt_enc'
       (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v) =
  cv_spt_enc'_o_sum_enc_list_enc_pr_1
    (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem spt_enc'_o_sum_enc_list_enc_pr_1_ho (x_v : spt (spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (spt_enc'
            (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                (spt_enc'' source_to_flat_environment_enc) ∘
              fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
            x_v) =
        cv_spt_enc'_o_sum_enc_list_enc_pr_1
          (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: T ⇒ from_misc_misc_app_list cv$Num (spt_enc' num_enc x_v) = cv_spt_enc'_num_enc (from_sptree_sptree_spt cv$Num x_v) -/
theorem spt_enc'_num_enc_ho (x_v : spt Nat) :
    True → from_misc_misc_app_list cv.Num (spt_enc' num_enc x_v) = cv_spt_enc'_num_enc (from_sptree_sptree_spt cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc' clos_known_val_approx_enc x_v) =
  cv_spt_enc'_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_v) -/
theorem spt_enc'_clos_known_val_approx_ho (x_v : spt val_approx) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc' clos_known_val_approx_enc x_v) =
        cv_spt_enc'_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc'' unit_enc x_t) = cv_spt_enc''_unit_enc (from_sptree_sptree_spt from_unit x_t) -/
theorem spt_enc''_unit_enc_ho (x_t : spt Unit) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' unit_enc x_t) =
        cv_spt_enc''_unit_enc (from_sptree_sptree_spt from_unit x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc'' source_to_flat_environment_enc x_t) =
  cv_spt_enc''_source_to_flat_envir (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_t) -/
theorem spt_enc''_source_to_flat_envir_ho (x_t : spt environment) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' source_to_flat_environment_enc x_t) =
        cv_spt_enc''_source_to_flat_envir (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc'' (prod_enc num_enc bvl_exp_enc) x_t) =
  cv_spt_enc''_prod_enc_num_enc_bvl (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) x_t) -/
theorem spt_enc''_prod_enc_num_enc_bvl_ho (x_t : spt (Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' (prod_enc num_enc bvl_exp_enc) x_t) =
        cv_spt_enc''_prod_enc_num_enc_bvl (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc'' (prod_enc num_enc bvi_exp_enc) x_t) =
  cv_spt_enc''_prod_enc_num_enc_bvi (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) x_t) -/
theorem spt_enc''_prod_enc_num_enc_bvi_ho (x_t : spt (Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' (prod_enc num_enc bvi_exp_enc) x_t) =
        cv_spt_enc''_prod_enc_num_enc_bvi (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (spt_enc''
       (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
        (λv1. if wf v1 then INL (toAList v1) else INR v1)) x_t) =
  cv_spt_enc''_o_sum_enc_list_enc_p (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) x_t) -/
theorem spt_enc''_o_sum_enc_list_enc_p_ho (x_t : spt (spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (spt_enc''
            (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v1 =>
              if wf v1 then Sum.inl (toAList v1) else Sum.inr v1)
            x_t) =
        cv_spt_enc''_o_sum_enc_list_enc_p (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (spt_enc''
       (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        (λv1. if wf v1 then INL (toAList v1) else INR v1)) x_t) =
  cv_spt_enc''_o_sum_enc_list_enc_p_2
    (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_t) -/
theorem spt_enc''_o_sum_enc_list_enc_p_2_ho (x_t : spt (spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (spt_enc''
            (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                (spt_enc'' source_to_flat_environment_enc) ∘
              fun v1 => if wf v1 then Sum.inl (toAList v1) else Sum.inr v1)
            x_t) =
        cv_spt_enc''_o_sum_enc_list_enc_p_2
          (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_t) := by replayed

/- HOL4: T ⇒ from_misc_misc_app_list cv$Num (spt_enc'' num_enc x_t) = cv_spt_enc''_num_enc (from_sptree_sptree_spt cv$Num x_t) -/
theorem spt_enc''_num_enc_ho (x_t : spt Nat) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' num_enc x_t) = cv_spt_enc''_num_enc (from_sptree_sptree_spt cv.Num x_t) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (spt_enc'' clos_known_val_approx_enc x_t) =
  cv_spt_enc''_clos_known_val_appro (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_t) -/
theorem spt_enc''_clos_known_val_appro_ho (x_t : spt val_approx) :
    True →
      from_misc_misc_app_list cv.Num (spt_enc'' clos_known_val_approx_enc x_t) =
        cv_spt_enc''_clos_known_val_appro (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_t) := by replayed

/- HOL4:  [.]
T ⇒
  from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_list (from_pair (from_option f_a) (from_option f_a))))
    (split_at_pki (λv8 v9. SND v9 = y_v0')
       (λv8 v9.
          case v9 of
            [] =>
              if NULL y_v1' then (y_v0,[],(y_v0',y_v1'')::y_v1)
              else
                (let
                   v10 = (FRONT y_v1',LAST y_v1')
                 in
                   case v10 of
                     (v11,v13,v14) =>
                       if v14 = y_v0' then (y_v0,SNOC (v13,NONE) v11,(y_v0',y_v1'')::(NONE,y_v0')::y_v1)
                       else (y_v0,y_v1',(y_v0',y_v1'')::y_v1))
          | v10::v11 => (v8 ++ v11,v10::(y_v0',y_v1'')::y_v1',y_v1)) x_v x_i x_acc) =
  cv_split_at_pki_lam_lam___SND_lam (from_list (from_pair (from_option f_a) (from_option f_a)) x_acc) (cv$Num x_i)
    (from_list (from_pair (from_option f_a) (from_option f_a)) x_v)
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1) (from_option f_a y_v1'')
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v0)
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1') (from_option f_a y_v0') -/
theorem split_at_pki_lam_lam___SND_lam_ho {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (y_v0' : Option α) (y_v1' : List (Option α × Option α)) (y_v0 : List (Option α × Option α)) (y_v1'' : Option α) (y_v1 : List (Option α × Option α)) (x_v : List (Option α × Option α)) (x_i : Nat) (x_acc : List (Option α × Option α)) :
    from_to f_a t_a →
      True →
        from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
              (from_list (from_pair (from_option f_a) (from_option f_a))))
            (split_at_pki (fun v8 v9 => Prod.snd v9 = y_v0')
              (fun v8 v9 =>
                match v9 with
                | [] =>
                  (if NULL y_v1' then (y_v0, [], (y_v0', y_v1'') :: y_v1)
                  else
                    let v10 := (FRONT y_v1', LAST y_v1');
                    match v10 with
                    | (v11, v12) =>
                      match v12 with
                      | (v13, v14) =>
                        if v14 = y_v0' then (y_v0, SNOC (v13, none) v11, (y_v0', y_v1'') :: (none, y_v0') :: y_v1)
                        else (y_v0, y_v1', (y_v0', y_v1'') :: y_v1))
                | v10 :: v11 => (APPEND v8 v11, v10 :: (y_v0', y_v1'') :: y_v1', y_v1))
              x_v x_i x_acc) =
          cv_split_at_pki_lam_lam___SND_lam (from_list (from_pair (from_option f_a) (from_option f_a)) x_acc) (cv.Num x_i)
            (from_list (from_pair (from_option f_a) (from_option f_a)) x_v)
            (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1) (from_option f_a y_v1'')
            (from_list (from_pair (from_option f_a) (from_option f_a)) y_v0)
            (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1') (from_option f_a y_v0') := by replayed_kernel

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num))
    (sort3_tail x_neg
       (λv6 v7.
          case v6 of
            (v8,v10,v11) =>
              case v7 of (v12,v14,v15) => if v10 = v14 then if v11 = v15 then v8 < v12 else v11 < v15 else v10 < v14)
       x_x x_y x_z) =
  cv_sort3_tail_lam_lam_pair_CASE_l (from_pair cv$Num (from_pair cv$Num cv$Num) x_z)
    (from_pair cv$Num (from_pair cv$Num cv$Num) x_y) (from_pair cv$Num (from_pair cv$Num cv$Num) x_x) (b2c x_neg) -/
theorem sort3_tail_lam_lam_pair_CASE_l_ho (x_neg : Prop) (x_x : Nat × Nat × Nat) (x_y : Nat × Nat × Nat) (x_z : Nat × Nat × Nat) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num))
          (sort3_tail x_neg
            (fun v6 v7 =>
              match v6 with
              | (v8, v9) =>
                match v9 with
                | (v10, v11) =>
                  match v7 with
                  | (v12, v13) =>
                    match v13 with
                    | (v14, v15) => if v10 = v14 then if v11 = v15 then v8 < v12 else v11 < v15 else v10 < v14)
            x_x x_y x_z) =
        cv_sort3_tail_lam_lam_pair_CASE_l (from_pair cv.Num (from_pair cv.Num cv.Num) x_z)
          (from_pair cv.Num (from_pair cv.Num cv.Num) x_y) (from_pair cv.Num (from_pair cv.Num cv.Num) x_x) (b2c x_neg) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num))
    (sort2_tail x_neg
       (λv4 v5.
          case v4 of
            (v6,v8,v9) =>
              case v5 of (v10,v12,v13) => if v8 = v12 then if v9 = v13 then v6 < v10 else v9 < v13 else v8 < v12) x_x
       x_y) =
  cv_sort2_tail_lam_lam_pair_CASE_l (from_pair cv$Num (from_pair cv$Num cv$Num) x_y)
    (from_pair cv$Num (from_pair cv$Num cv$Num) x_x) (b2c x_neg) -/
theorem sort2_tail_lam_lam_pair_CASE_l_ho (x_neg : Prop) (x_x : Nat × Nat × Nat) (x_y : Nat × Nat × Nat) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num))
          (sort2_tail x_neg
            (fun v4 v5 =>
              match v4 with
              | (v6, v7) =>
                match v7 with
                | (v8, v9) =>
                  match v5 with
                  | (v10, v11) =>
                    match v11 with
                    | (v12, v13) => if v8 = v12 then if v9 = v13 then v6 < v10 else v9 < v13 else v8 < v12)
            x_x x_y) =
        cv_sort2_tail_lam_lam_pair_CASE_l (from_pair cv.Num (from_pair cv.Num cv.Num) x_y)
          (from_pair cv.Num (from_pair cv.Num cv.Num) x_x) (b2c x_neg) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc
       (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) ∘
        (λv0. if wf v0 then INL (toAList v0) else INR v0))
       (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc))) x_v) =
  cv_prod_enc_o_sum_enc_list_enc_pr
    (from_pair (from_sptree_sptree_spt from_unit)
       (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) x_v) -/
theorem prod_enc_o_sum_enc_list_enc_pr_ho (x_v : spt Unit × List (Nat × Nat × closLang.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc
            (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) ∘ fun v0 =>
              if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)
            (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc))) x_v) =
        cv_prod_enc_o_sum_enc_list_enc_pr
          (from_pair (from_sptree_sptree_spt from_unit)
            (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc unit_enc x_v) =
  cv_prod_enc_num_enc_unit_enc (from_pair cv$Num from_unit x_v) -/
theorem prod_enc_num_enc_unit_enc_ho (x_v : Nat × Unit) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc unit_enc x_v) =
        cv_prod_enc_num_enc_unit_enc (from_pair cv.Num from_unit x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' unit_enc) x_v) =
  cv_prod_enc_num_enc_spt_enc'_unit (from_pair cv$Num (from_sptree_sptree_spt from_unit) x_v) -/
theorem prod_enc_num_enc_spt_enc'_unit_ho (x_v : Nat × spt Unit) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' unit_enc) x_v) =
        cv_prod_enc_num_enc_spt_enc'_unit (from_pair cv.Num (from_sptree_sptree_spt from_unit) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' source_to_flat_environment_enc) x_v) =
  cv_prod_enc_num_enc_spt_enc'_sour
    (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem prod_enc_num_enc_spt_enc'_sour_ho (x_v : Nat × spt environment) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' source_to_flat_environment_enc) x_v) =
        cv_prod_enc_num_enc_spt_enc'_sour
          (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' (prod_enc num_enc bvi_exp_enc)) x_v) =
  cv_prod_enc_num_enc_spt_enc'_prod (from_pair cv$Num (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp)) x_v) -/
theorem prod_enc_num_enc_spt_enc'_prod_ho (x_v : Nat × spt (Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' (prod_enc num_enc bvi_exp_enc)) x_v) =
        cv_prod_enc_num_enc_spt_enc'_prod
          (from_pair cv.Num (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' (prod_enc num_enc bvl_exp_enc)) x_v) =
  cv_prod_enc_num_enc_spt_enc'_prod_2
    (from_pair cv$Num (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp)) x_v) -/
theorem prod_enc_num_enc_spt_enc'_prod_2_ho (x_v : Nat × spt (Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' (prod_enc num_enc bvl_exp_enc)) x_v) =
        cv_prod_enc_num_enc_spt_enc'_prod_2
          (from_pair cv.Num (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc num_enc
       (spt_enc'
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
           (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v) =
  cv_prod_enc_num_enc_spt_enc'_o_su (from_pair cv$Num (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num)) x_v) -/
theorem prod_enc_num_enc_spt_enc'_o_su_ho (x_v : Nat × spt (spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc num_enc
            (spt_enc'
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
                if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
            x_v) =
        cv_prod_enc_num_enc_spt_enc'_o_su (from_pair cv.Num (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc num_enc
       (spt_enc'
          (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
             (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v) =
  cv_prod_enc_num_enc_spt_enc'_o_su_2
    (from_pair cv$Num (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment))
       x_v) -/
theorem prod_enc_num_enc_spt_enc'_o_su_2_ho (x_v : Nat × spt (spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc num_enc
            (spt_enc'
              (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                  (spt_enc'' source_to_flat_environment_enc) ∘
                fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
            x_v) =
        cv_prod_enc_num_enc_spt_enc'_o_su_2
          (from_pair cv.Num
            (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' num_enc) x_v) =
  cv_prod_enc_num_enc_spt_enc'_num_ (from_pair cv$Num (from_sptree_sptree_spt cv$Num) x_v) -/
theorem prod_enc_num_enc_spt_enc'_num__ho (x_v : Nat × spt Nat) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' num_enc) x_v) =
        cv_prod_enc_num_enc_spt_enc'_num_ (from_pair cv.Num (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (spt_enc' clos_known_val_approx_enc) x_v) =
  cv_prod_enc_num_enc_spt_enc'_clos
    (from_pair cv$Num (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) -/
theorem prod_enc_num_enc_spt_enc'_clos_ho (x_v : Nat × spt val_approx) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (spt_enc' clos_known_val_approx_enc) x_v) =
        cv_prod_enc_num_enc_spt_enc'_clos
          (from_pair cv.Num (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc source_to_flat_environment_enc x_v) =
  cv_prod_enc_num_enc_source_to_fla (from_pair cv$Num from_source_to_flat_source_to_flat_environment x_v) -/
theorem prod_enc_num_enc_source_to_fla_ho (x_v : Nat × environment) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc source_to_flat_environment_enc x_v) =
        cv_prod_enc_num_enc_source_to_fla (from_pair cv.Num from_source_to_flat_source_to_flat_environment x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) x_v) =
  cv_prod_enc_num_enc_prod_enc_num_ (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp) x_v) -/
theorem prod_enc_num_enc_prod_enc_num__ho (x_v : Nat × Nat × bvi.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) x_v) =
        cv_prod_enc_num_enc_prod_enc_num_ (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) x_v) =
  cv_prod_enc_num_enc_prod_enc_num__3 (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp) x_v) -/
theorem prod_enc_num_enc_prod_enc_num__3_ho (x_v : Nat × Nat × closLang.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) x_v) =
        cv_prod_enc_num_enc_prod_enc_num__3 (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) x_v) =
  cv_prod_enc_num_enc_prod_enc_num__2 (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp) x_v) -/
theorem prod_enc_num_enc_prod_enc_num__2_ho (x_v : Nat × Nat × bvl.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) x_v) =
        cv_prod_enc_num_enc_prod_enc_num__2 (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))) x_v) =
  cv_prod_enc_num_enc_option_enc_pr
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))) x_v) -/
theorem prod_enc_num_enc_option_enc_pr_ho (x_v : Nat × Option (Nat × List (Nat × Nat))) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))) x_v) =
        cv_prod_enc_num_enc_option_enc_pr
          (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc num_enc
       (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
        (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v) =
  cv_prod_enc_num_enc_o_sum_enc_lis (from_pair cv$Num (from_sptree_sptree_spt cv$Num) x_v) -/
theorem prod_enc_num_enc_o_sum_enc_lis_ho (x_v : Nat × spt Nat) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc num_enc
            (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
              if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
            x_v) =
        cv_prod_enc_num_enc_o_sum_enc_lis (from_pair cv.Num (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc num_enc
       (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v) =
  cv_prod_enc_num_enc_o_sum_enc_lis_2
    (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem prod_enc_num_enc_o_sum_enc_lis_2_ho (x_v : Nat × spt environment) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc num_enc
            (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                (spt_enc'' source_to_flat_environment_enc) ∘
              fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
            x_v) =
        cv_prod_enc_num_enc_o_sum_enc_lis_2
          (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc num_enc x_v) =
  cv_prod_enc_num_enc_num_enc (from_pair cv$Num cv$Num x_v) -/
theorem prod_enc_num_enc_num_enc_ho (x_v : Nat × Nat) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc num_enc x_v) =
        cv_prod_enc_num_enc_num_enc (from_pair cv.Num cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)) x_v) =
  cv_prod_enc_num_enc_list_enc_prod (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)) x_v) -/
theorem prod_enc_num_enc_list_enc_prod_ho (x_v : Nat × List (Nat × Nat)) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)) x_v) =
        cv_prod_enc_num_enc_list_enc_prod (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc closLang_exp_enc x_v) =
  cv_prod_enc_num_enc_closLang_exp_ (from_pair cv$Num from_closLang_closLang_exp x_v) -/
theorem prod_enc_num_enc_closLang_exp__ho (x_v : Nat × closLang.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc closLang_exp_enc x_v) =
        cv_prod_enc_num_enc_closLang_exp_ (from_pair cv.Num from_closLang_closLang_exp x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc clos_known_val_approx_enc x_v) =
  cv_prod_enc_num_enc_clos_known_va (from_pair cv$Num from_clos_known_clos_known_val_approx x_v) -/
theorem prod_enc_num_enc_clos_known_va_ho (x_v : Nat × val_approx) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc clos_known_val_approx_enc x_v) =
        cv_prod_enc_num_enc_clos_known_va (from_pair cv.Num from_clos_known_clos_known_val_approx x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc bvl_exp_enc x_v) =
  cv_prod_enc_num_enc_bvl_exp_enc (from_pair cv$Num from_bvl_bvl_exp x_v) -/
theorem prod_enc_num_enc_bvl_exp_enc_ho (x_v : Nat × bvl.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc bvl_exp_enc x_v) =
        cv_prod_enc_num_enc_bvl_exp_enc (from_pair cv.Num from_bvl_bvl_exp x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc num_enc bvi_exp_enc x_v) =
  cv_prod_enc_num_enc_bvi_exp_enc (from_pair cv$Num from_bvi_bvi_exp x_v) -/
theorem prod_enc_num_enc_bvi_exp_enc_ho (x_v : Nat × bvi.exp) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc num_enc bvi_exp_enc x_v) =
        cv_prod_enc_num_enc_bvi_exp_enc (from_pair cv.Num from_bvi_bvi_exp x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc mlstring_enc source_to_flat_var_name_enc x_v) =
  cv_prod_enc_mlstring_enc_source_t
    (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name x_v) -/
theorem prod_enc_mlstring_enc_source_t_ho (x_v : mlstring × var_name) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc mlstring_enc source_to_flat_var_name_enc x_v) =
        cv_prod_enc_mlstring_enc_source_t
          (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (prod_enc mlstring_enc (prod_enc num_enc num_enc) x_v) =
  cv_prod_enc_mlstring_enc_prod_enc (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num) x_v) -/
theorem prod_enc_mlstring_enc_prod_enc_ho (x_v : mlstring × Nat × Nat) :
    True →
      from_misc_misc_app_list cv.Num (prod_enc mlstring_enc (prod_enc num_enc num_enc) x_v) =
        cv_prod_enc_mlstring_enc_prod_enc (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) x_v) =
  cv_prod_enc_mlstring_enc_prod_enc_2
    (from_pair from_mlstring_mlstring_mlstring
       (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_v) -/
theorem prod_enc_mlstring_enc_prod_enc_2_ho (x_v : mlstring × Nat × Option (Nat × List (Nat × Nat))) :
    True →
      from_misc_misc_app_list cv.Num
          (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))))
            x_v) =
        cv_prod_enc_mlstring_enc_prod_enc_2
          (from_pair from_mlstring_mlstring_mlstring
            (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))) x_v) =
  cv_option_enc_prod_enc_num_enc_li (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem option_enc_prod_enc_num_enc_li_ho (x_v : Option (Nat × List (Nat × Nat))) :
    True →
      from_misc_misc_app_list cv.Num (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))) x_v) =
        cv_option_enc_prod_enc_num_enc_li (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (option_enc
       (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
        (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v) =
  cv_option_enc_o_sum_enc_list_enc_ (from_option (from_sptree_sptree_spt cv$Num) x_v) -/
theorem option_enc_o_sum_enc_list_enc__ho (x_v : Option (spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (option_enc
            (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
              if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
            x_v) =
        cv_option_enc_o_sum_enc_list_enc_ (from_option (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (option_enc (list_enc ffi_ffiname_enc) x_v) =
  cv_option_enc_list_enc_ffi_ffinam (from_option (from_list from_ffi_ffi_ffiname) x_v) -/
theorem option_enc_list_enc_ffi_ffinam_ho (x_v : Option (List ffiname)) :
    True →
      from_misc_misc_app_list cv.Num (option_enc (list_enc ffi_ffiname_enc) x_v) =
        cv_option_enc_list_enc_ffi_ffinam (from_option (from_list from_ffi_ffi_ffiname) x_v) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (option_enc clos_known_config_enc x_v) =
  cv_option_enc_clos_known_config_e (from_option from_clos_known_clos_known_config x_v) -/
theorem option_enc_clos_known_config_e_ho (x_v : Option clos_known.config) :
    True →
      from_misc_misc_app_list cv.Num (option_enc clos_known_config_enc x_v) =
        cv_option_enc_clos_known_config_e (from_option from_clos_known_clos_known_config x_v) := by replayed

/- HOL4: T ⇒
  from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc' num_enc' x_v) =
  cv_option_enc'_num_enc' (from_option cv$Num x_v) -/
theorem option_enc'_num_enc'_ho (x_v : Option Nat) :
    True →
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc' num_enc' x_v) =
        cv_option_enc'_num_enc' (from_option cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc' (list_enc' num_enc') x_v) =
  cv_option_enc'_list_enc'_num_enc' (from_option (from_list cv$Num) x_v) -/
theorem option_enc'_list_enc'_num_enc'_ho (x_v : Option (List Nat)) :
    True →
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc' (list_enc' num_enc') x_v) =
        cv_option_enc'_list_enc'_num_enc' (from_option (from_list cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (mapi (λv1 v2. (let v3 = lookup v1 y_t1 in case v3 of NONE => v2 | SOME v4 => heu_max v2 v4)) x_pt) =
  cv_mapi_lam_lam_LET_lam_option_CA
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_pt)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) y_t1) -/
theorem mapi_lam_lam_LET_lam_option_CA_ho (y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) :
    True →
      from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
          (mapi
            (fun v1 v2 =>
              let v3 := lookup v1 y_t1;
              match v3 with
              | none => v2
              | some v4 => heu_max v2 v4)
            x_pt) =
        cv_mapi_lam_lam_LET_lam_option_CA
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_pt)
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) y_t1) := by replayed_kernel

/- HOL4: T ⇒
  from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (mapi0 (λv0 v1. (let v2 = lookup v0 y_y_t1 in case v2 of NONE => v1 | SOME v3 => heu_max v1 v3)) x_i x_v) =
  cv_mapi0_lam_lam_LET_lam_option_C
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_v)
    (cv$Num x_i)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) y_y_t1) -/
theorem mapi0_lam_lam_LET_lam_option_C_ho (y_y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) (x_i : Nat) (x_v : spt (Nat × Nat × Nat × Nat × Nat)) :
    True →
      from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
          (mapi0
            (fun v0 v1 =>
              let v2 := lookup v0 y_y_t1;
              match v2 with
              | none => v1
              | some v3 => heu_max v1 v3)
            x_i x_v) =
        cv_mapi0_lam_lam_LET_lam_option_C
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_v)
          (cv.Num x_i)
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
            y_y_t1) := by replayed_kernel

/- HOL4: T ⇒
  from_list cv$Num (MAP (total_colour y_colour) x_v) =
  cv_MAP_total_colour (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem MAP_total_colour_ho (y_colour : spt Nat) (x_v : List Nat) :
    True →
      from_list cv.Num (MAP (total_colour y_colour) x_v) =
        cv_MAP_total_colour (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (total_colour y_colour ∘ FST) x_v) =
  cv_MAP_o_total_colour_FST_toAList (from_list (from_pair cv$Num f_a) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem MAP_o_total_colour_FST_toAList_ho {α : Type} [Nonempty α] (y_colour : spt Nat) (x_v : List (Nat × α)) (f_a : α → cv) :
    True →
      from_list cv.Num (MAP (total_colour y_colour ∘ Prod.fst) x_v) =
        cv_MAP_o_total_colour_FST_toAList (from_list (from_pair cv.Num f_a) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: T ⇒
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP num_enc' x_v) = cv_MAP_num_enc' (from_list cv$Num x_v) -/
theorem MAP_num_enc'_ho (x_v : List Nat) :
    True →
      from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP num_enc' x_v) =
        cv_MAP_num_enc' (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP mlstring_enc' x_v) =
  cv_MAP_mlstring_enc' (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem MAP_mlstring_enc'_ho (x_v : List mlstring) :
    True →
      from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP mlstring_enc' x_v) =
        cv_MAP_mlstring_enc' (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (lookup_eq y_cs) x_v) =
  cv_MAP_lookup_eq (from_list cv$Num x_v) (from_word_copy_word_copy_copy_state y_cs) -/
theorem MAP_lookup_eq_ho (y_cs : copy_state) (x_v : List Nat) :
    True →
      from_list cv.Num (MAP (lookup_eq y_cs) x_v) =
        cv_MAP_lookup_eq (from_list cv.Num x_v) (from_word_copy_word_copy_copy_state y_cs) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num))
    (MAP (λv0. case v0 of (v1,v3,v4) => if v3 ≤ v4 then (v1,v3,v4) else (v1,v4,v3)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair' (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_ho (x_v : List (Nat × Nat × Nat)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num))
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                match v2 with
                | (v3, v4) => if v3 ≤ v4 then (v1, v3, v4) else (v1, v4, v3))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair' (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num)
    (MAP (λv0. case v0 of (v1,v2) => (let v3 = ALOOKUP y_l1 v2 in case v3 of NONE => (v1,v2) | SOME v4 => (v1,v4))) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_LET_ (from_list (from_pair cv$Num cv$Num) x_v) (from_list (from_pair cv$Num cv$Num) y_l1) -/
theorem MAP_lam_pair_CASE_lam_lam_LET__ho (y_l1 : List (Nat × Nat)) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                let v3 := ALOOKUP y_l1 v2;
                match v3 with
                | none => (v1, v2)
                | some v4 => (v1, v4))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_LET_ (from_list (from_pair cv.Num cv.Num) x_v)
          (from_list (from_pair cv.Num cv.Num) y_l1) := by replayed_kernel

/- HOL4: T ⇒
  from_list (from_pair cv$Num f_a) (MAP (λv0. case v0 of (v1,v2) => (total_colour y_colour v1,v2)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___to (from_list (from_pair cv$Num f_a) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem MAP_lam_pair_CASE_lam_lam___to_ho {α : Type} [Nonempty α] (f_a : α → cv) (y_colour : spt Nat) (x_v : List (Nat × α)) :
    True →
      from_list (from_pair cv.Num f_a)
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) => (total_colour y_colour v1, v2))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___to (from_list (from_pair cv.Num f_a) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: T ⇒
  from_list (from_pair (from_option f_a) (from_option f_a)) (MAP (λv0. case v0 of (v1,v2) => (SOME v1,SOME v2)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___SO (from_list (from_pair f_a f_a) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam___SO_ho {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (α × α)) :
    True →
      from_list (from_pair (from_option f_a) (from_option f_a))
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) => (some v1, some v2))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___SO (from_list (from_pair f_a f_a) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (MAP (λv4. case v4 of (v5,v6) => (v6,v5)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam__ (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam___ho (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (MAP
            (fun v4 =>
              match v4 with
              | (v5, v6) => (v6, v5))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam__ (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (MAP (λv2. case v2 of (v3,v4) => (v3,canonicalRegs y_v v4)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___ca (from_list (from_pair cv$Num cv$Num) x_v) (from_word_cse_word_cse_knowledge y_v) -/
theorem MAP_lam_pair_CASE_lam_lam___ca_ho (y_v : knowledge) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (MAP
            (fun v2 =>
              match v2 with
              | (v3, v4) => (v3, canonicalRegs y_v v4))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___ca (from_list (from_pair cv.Num cv.Num) x_v) (from_word_cse_word_cse_knowledge y_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num from_unit) (MAP (λv0. case v0 of (v1,v2) => (adjust_var v1,())) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___ad (from_list (from_pair cv$Num from_unit) x_v) -/
theorem MAP_lam_pair_CASE_lam_lam___ad_ho (x_v : List (Nat × Unit)) :
    True →
      from_list (from_pair cv.Num from_unit)
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, _) => (adjust_var v1, ()))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___ad (from_list (from_pair cv.Num from_unit) x_v) := by replayed

/- HOL4: T ⇒
  from_list from_mlstring_mlstring_mlstring (MAP (λv0. implode (STRCAT v0 "\n")) x_v) =
  cv_MAP_lam_implode_APPEND_CONS_CH (from_list (from_list from_char) x_v) -/
theorem MAP_lam_implode_APPEND_CONS_CH_ho (x_v : List (List char)) :
    True →
      from_list from_mlstring_mlstring_mlstring (MAP (fun v0 => implode (APPEND v0 (lit "\n"))) x_v) =
        cv_MAP_lam_implode_APPEND_CONS_CH (from_list (from_list from_char) x_v) := by replayed

/- HOL4: T ⇒ from_list (from_pair cv$Num from_unit) (MAP (λv1. (v1,())) x_v) = cv_MAP_lam___one (from_list cv$Num x_v) -/
theorem MAP_lam___one_ho (x_v : List Nat) :
    True →
      from_list (from_pair cv.Num from_unit) (MAP (fun v1 => (v1, ())) x_v) =
        cv_MAP_lam___one (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP closLang_const_part_enc' x_v) =
  cv_MAP_closLang_const_part_enc' (from_list from_closLang_closLang_const_part x_v) -/
theorem MAP_closLang_const_part_enc'_ho (x_v : List const_part) :
    True →
      from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP closLang_const_part_enc' x_v) =
        cv_MAP_closLang_const_part_enc' (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: T ⇒
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP chr_enc' x_v) =
  cv_MAP_chr_enc' (from_list from_char x_v) -/
theorem MAP_chr_enc'_ho (x_v : List char) :
    True →
      from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP chr_enc' x_v) =
        cv_MAP_chr_enc' (from_list from_char x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (canonicalRegs y_data) x_v) =
  cv_MAP_canonicalRegs (from_list cv$Num x_v) (from_word_cse_word_cse_knowledge y_data) -/
theorem MAP_canonicalRegs_ho (y_data : knowledge) (x_v : List Nat) :
    True →
      from_list cv.Num (MAP (canonicalRegs y_data) x_v) =
        cv_MAP_canonicalRegs (from_list cv.Num x_v) (from_word_cse_word_cse_knowledge y_data) := by replayed

/- HOL4: T ⇒
  from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp))
    (list_mapi x_i (λv0 v1. case v1 of (v2,v3) => (v2,LENGTH v3,TypeStamp v2 y_stamp v0)) x_v) =
  cv_list_mapi_0_lam_lam_pair_CASE_' (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) x_v)
    (cv$Num y_stamp) (cv$Num x_i) -/
theorem list_mapi_0_lam_lam_pair_CASE__ho {α : Type} [Nonempty α] (x_i : Nat) (y_stamp : Nat) (x_v : List (mlstring × List α)) (f_a : α → cv) :
    True →
      from_list
          (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp))
          (list_mapi x_i
            (fun v0 v1 =>
              match v1 with
              | (v2, v3) => (v2, LENGTH v3, TypeStamp v2 y_stamp v0))
            x_v) =
        cv_list_mapi_0_lam_lam_pair_CASE_' (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) x_v)
          (cv.Num y_stamp) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc unit_enc) x_xs) =
  cv_list_enc_prod_enc_num_enc_unit (from_list (from_pair cv$Num from_unit) x_xs) -/
theorem list_enc_prod_enc_num_enc_unit_ho (x_xs : List (Nat × Unit)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc unit_enc) x_xs) =
        cv_list_enc_prod_enc_num_enc_unit (from_list (from_pair cv.Num from_unit) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc source_to_flat_environment_enc) x_xs) =
  cv_list_enc_prod_enc_num_enc_sour (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment) x_xs) -/
theorem list_enc_prod_enc_num_enc_sour_ho (x_xs : List (Nat × environment)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc source_to_flat_environment_enc) x_xs) =
        cv_list_enc_prod_enc_num_enc_sour
          (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc)) x_xs) =
  cv_list_enc_prod_enc_num_enc_prod (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)) x_xs) -/
theorem list_enc_prod_enc_num_enc_prod_ho (x_xs : List (Nat × Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc)) x_xs) =
        cv_list_enc_prod_enc_num_enc_prod (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)) x_xs) =
  cv_list_enc_prod_enc_num_enc_prod_3 (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)) x_xs) -/
theorem list_enc_prod_enc_num_enc_prod_3_ho (x_xs : List (Nat × Nat × closLang.exp)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)) x_xs) =
        cv_list_enc_prod_enc_num_enc_prod_3
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc)) x_xs) =
  cv_list_enc_prod_enc_num_enc_prod_2 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_xs) -/
theorem list_enc_prod_enc_num_enc_prod_2_ho (x_xs : List (Nat × Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc)) x_xs) =
        cv_list_enc_prod_enc_num_enc_prod_2 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (list_enc
       (prod_enc num_enc
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
           (λv1. if wf v1 then INL (toAList v1) else INR v1))) x_xs) =
  cv_list_enc_prod_enc_num_enc_o_su (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)) x_xs) -/
theorem list_enc_prod_enc_num_enc_o_su_ho (x_xs : List (Nat × spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (list_enc
            (prod_enc num_enc
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v1 =>
                if wf v1 then Sum.inl (toAList v1) else Sum.inr v1))
            x_xs) =
        cv_list_enc_prod_enc_num_enc_o_su (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (list_enc
       (prod_enc num_enc
          (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
             (spt_enc'' source_to_flat_environment_enc) ∘ (λv1. if wf v1 then INL (toAList v1) else INR v1))) x_xs) =
  cv_list_enc_prod_enc_num_enc_o_su_2
    (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_xs) -/
theorem list_enc_prod_enc_num_enc_o_su_2_ho (x_xs : List (Nat × spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (list_enc
            (prod_enc num_enc
              (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                  (spt_enc'' source_to_flat_environment_enc) ∘
                fun v1 => if wf v1 then Sum.inl (toAList v1) else Sum.inr v1))
            x_xs) =
        cv_list_enc_prod_enc_num_enc_o_su_2
          (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc num_enc) x_xs) =
  cv_list_enc_prod_enc_num_enc_num_ (from_list (from_pair cv$Num cv$Num) x_xs) -/
theorem list_enc_prod_enc_num_enc_num__ho (x_xs : List (Nat × Nat)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc num_enc) x_xs) =
        cv_list_enc_prod_enc_num_enc_num_ (from_list (from_pair cv.Num cv.Num) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc num_enc clos_known_val_approx_enc) x_xs) =
  cv_list_enc_prod_enc_num_enc_clos (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx) x_xs) -/
theorem list_enc_prod_enc_num_enc_clos_ho (x_xs : List (Nat × val_approx)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc num_enc clos_known_val_approx_enc) x_xs) =
        cv_list_enc_prod_enc_num_enc_clos (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x_xs) =
  cv_list_enc_prod_enc_mlstring_enc
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) x_xs) -/
theorem list_enc_prod_enc_mlstring_enc_ho (x_xs : List (mlstring × Nat × Nat)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x_xs) =
        cv_list_enc_prod_enc_mlstring_enc
          (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (list_enc
       (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))))
       x_xs) =
  cv_list_enc_prod_enc_mlstring_enc_3
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))) x_xs) -/
theorem list_enc_prod_enc_mlstring_enc_3_ho (x_xs : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) :
    True →
      from_misc_misc_app_list cv.Num
          (list_enc
            (prod_enc mlstring_enc
              (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))))
            x_xs) =
        cv_list_enc_prod_enc_mlstring_enc_3
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
            x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) x_xs) =
  cv_list_enc_prod_enc_mlstring_enc_2
    (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_xs) -/
theorem list_enc_prod_enc_mlstring_enc_2_ho (x_xs : List (mlstring × var_name)) :
    True →
      from_misc_misc_app_list cv.Num (list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) x_xs) =
        cv_list_enc_prod_enc_mlstring_enc_2
          (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (list_enc
       (option_enc
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
           (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_xs) =
  cv_list_enc_option_enc_o_sum_enc_ (from_list (from_option (from_sptree_sptree_spt cv$Num)) x_xs) -/
theorem list_enc_option_enc_o_sum_enc__ho (x_xs : List (Option (spt Nat))) :
    True →
      from_misc_misc_app_list cv.Num
          (list_enc
            (option_enc
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
                if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
            x_xs) =
        cv_list_enc_option_enc_o_sum_enc_ (from_list (from_option (from_sptree_sptree_spt cv.Num)) x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc mlstring_enc x_xs) =
  cv_list_enc_mlstring_enc_recordty (from_list from_mlstring_mlstring_mlstring x_xs) -/
theorem list_enc_mlstring_enc_recordty_ho (x_xs : List mlstring) :
    True →
      from_misc_misc_app_list cv.Num (list_enc mlstring_enc x_xs) =
        cv_list_enc_mlstring_enc_recordty (from_list from_mlstring_mlstring_mlstring x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc lab_to_target_shmem_info_num_enc x_xs) =
  cv_list_enc_lab_to_target_shmem_i (from_list from_lab_to_target_lab_to_target_shmem_info_num x_xs) -/
theorem list_enc_lab_to_target_shmem_i_ho (x_xs : List shmem_info_num) :
    True →
      from_misc_misc_app_list cv.Num (list_enc lab_to_target_shmem_info_num_enc x_xs) =
        cv_list_enc_lab_to_target_shmem_i (from_list from_lab_to_target_lab_to_target_shmem_info_num x_xs) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (list_enc ffi_ffiname_enc x_xs) =
  cv_list_enc_ffi_ffiname_enc (from_list from_ffi_ffi_ffiname x_xs) -/
theorem list_enc_ffi_ffiname_enc_ho (x_xs : List ffiname) :
    True →
      from_misc_misc_app_list cv.Num (list_enc ffi_ffiname_enc x_xs) =
        cv_list_enc_ffi_ffiname_enc (from_list from_ffi_ffi_ffiname x_xs) := by replayed

/- HOL4: T ⇒ from_misc_misc_app_list cv$Num (list_enc char_enc x_xs) = cv_list_enc_char_enc (from_list from_char x_xs) -/
theorem list_enc_char_enc_ho (x_xs : List char) :
    True → from_misc_misc_app_list cv.Num (list_enc char_enc x_xs) = cv_list_enc_char_enc (from_list from_char x_xs) := by replayed

/- HOL4: T ⇒
  from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' num_enc' x_xs) =
  cv_list_enc'_num_enc' (from_list cv$Num x_xs) -/
theorem list_enc'_num_enc'_ho (x_xs : List Nat) :
    True →
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' num_enc' x_xs) =
        cv_list_enc'_num_enc' (from_list cv.Num x_xs) := by replayed

/- HOL4: T ⇒
  from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' closLang_const_part_enc' x_xs) =
  cv_list_enc'_closLang_const_part_ (from_list from_closLang_closLang_const_part x_xs) -/
theorem list_enc'_closLang_const_part__ho (x_xs : List const_part) :
    True →
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' closLang_const_part_enc' x_xs) =
        cv_list_enc'_closLang_const_part_ (from_list from_closLang_closLang_const_part x_xs) := by replayed

/- HOL4: T ⇒
  from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' chr_enc' x_xs) =
  cv_list_enc'_chr_enc' (from_list from_char x_xs) -/
theorem list_enc'_chr_enc'_ho (x_xs : List char) :
    True →
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (list_enc' chr_enc' x_xs) =
        cv_list_enc'_chr_enc' (from_list from_char x_xs) := by replayed

/- HOL4: T ⇒
  from_option (from_pair cv$Num from_stackLang_stackLang_store_name) (INDEX_FIND x_i (λv0. v0 = y_name) x_v) =
  cv_INDEX_FIND_0_lam___store_list (from_list from_stackLang_stackLang_store_name x_v)
    (from_stackLang_stackLang_store_name y_name) (cv$Num x_i) -/
theorem INDEX_FIND_0_lam___store_list_ho (x_i : Nat) (y_name : store_name) (x_v : List store_name) :
    True →
      from_option (from_pair cv.Num from_stackLang_stackLang_store_name) (INDEX_FIND x_i (fun v0 => v0 = y_name) x_v) =
        cv_INDEX_FIND_0_lam___store_list (from_list from_stackLang_stackLang_store_name x_v)
          (from_stackLang_stackLang_store_name y_name) (cv.Num x_i) := by replayed

/- HOL4: T ⇒ from_list cv$Num (genlist x_i (λv0. 2 * v0) x_v) = cv_genlist_0_lam___2 (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam___2_ho (x_i : Nat) (x_v : Nat) :
    True → from_list cv.Num (genlist x_i (fun v0 => 2 * v0) x_v) = cv_genlist_0_lam___2 (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_unit (FOLDR sec_get_zero_labs_acc x_e x_v) =
  cv_FOLDR_sec_get_zero_labs_acc_LN (from_list from_labLang_labLang_sec x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem FOLDR_sec_get_zero_labs_acc_LN_ho (x_e : spt Unit) (x_v : List sec) :
    True →
      from_sptree_sptree_spt from_unit (FOLDR sec_get_zero_labs_acc x_e x_v) =
        cv_FOLDR_sec_get_zero_labs_acc_LN (from_list from_labLang_labLang_sec x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_unit (FOLDR line_get_zero_labs_acc x_e x_v) =
  cv_FOLDR_line_get_zero_labs_acc (from_list from_labLang_labLang_line x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem FOLDR_line_get_zero_labs_acc_ho (x_e : spt Unit) (x_v : List line) :
    True →
      from_sptree_sptree_spt from_unit (FOLDR line_get_zero_labs_acc x_e x_v) =
        cv_FOLDR_line_get_zero_labs_acc (from_list from_labLang_labLang_line x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (prod_enc num_enc num_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc_ (from_list (from_pair cv$Num cv$Num) x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__ho (x_e : app_list Nat) (x_v : List (Nat × Nat)) :
    True →
      from_misc_misc_app_list cv.Num (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc num_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc_ (from_list (from_pair cv.Num cv.Num) x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__9 (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__9_ho (x_e : app_list Nat) (x_v : List (Nat × Nat × closLang.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__9
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__8 (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__8_ho (x_e : app_list Nat) (x_v : List (Nat × Nat × bvl.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__8 (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__7 (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__7_ho (x_e : app_list Nat) (x_v : List (Nat × Nat × bvi.exp)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__7 (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc num_enc source_to_flat_environment_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__6 (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__6_ho (x_e : app_list Nat) (x_v : List (Nat × environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc source_to_flat_environment_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__6
          (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR
       (λv0 v1.
          Append
            (prod_enc num_enc
               (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                  (spt_enc'' source_to_flat_environment_enc) ∘ (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1)
       x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__5
    (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__5_ho (x_e : app_list Nat) (x_v : List (Nat × spt environment)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR
            (fun v0 v1 =>
              app_list.Append
                (prod_enc num_enc
                  (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                      (spt_enc'' source_to_flat_environment_enc) ∘
                    fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
                  v0)
                v1)
            x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__5
          (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR
       (λv0 v1.
          Append
            (prod_enc mlstring_enc
               (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__4
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))))) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__4_ho (x_e : app_list Nat) (x_v : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR
            (fun v0 v1 =>
              app_list.Append
                (prod_enc mlstring_enc
                  (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) v0)
                v1)
            x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__4
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))))
            x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc mlstring_enc source_to_flat_var_name_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__3
    (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__3_ho (x_e : app_list Nat) (x_v : List (mlstring × var_name)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc mlstring_enc source_to_flat_var_name_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__3
          (from_list (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR
       (λv0 v1.
          Append
            (prod_enc num_enc
               (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
                (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__2 (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__2_ho (x_e : app_list Nat) (x_v : List (Nat × spt Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR
            (fun v0 v1 =>
              app_list.Append
                (prod_enc num_enc
                  (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
                    if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
                  v0)
                v1)
            x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__2 (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR (λv0 v1. Append (prod_enc mlstring_enc (prod_enc num_enc num_enc) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__1
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__1_ho (x_e : app_list Nat) (x_v : List (mlstring × Nat × Nat)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc mlstring_enc (prod_enc num_enc num_enc) v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__1
          (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (prod_enc num_enc clos_known_val_approx_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__11 (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__11_ho (x_e : app_list Nat) (x_v : List (Nat × val_approx)) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc clos_known_val_approx_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__11 (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (prod_enc num_enc unit_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_prod_enc__10 (from_list (from_pair cv$Num from_unit) x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_prod_enc__10_ho (x_e : app_list Nat) (x_v : List (Nat × Unit)) :
    True →
      from_misc_misc_app_list cv.Num (FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc unit_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_prod_enc__10 (from_list (from_pair cv.Num from_unit) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num
    (FOLDR
       (λv0 v1.
          Append
            (option_enc
               (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
                (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_option_en (from_list (from_option (from_sptree_sptree_spt cv$Num)) x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_option_en_ho (x_e : app_list Nat) (x_v : List (Option (spt Nat))) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR
            (fun v0 v1 =>
              app_list.Append
                (option_enc
                  (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
                    if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
                  v0)
                v1)
            x_e x_v) =
        cv_FOLDR_lam_lam_Append_option_en (from_list (from_option (from_sptree_sptree_spt cv.Num)) x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (mlstring_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_mlstring_ (from_list from_mlstring_mlstring_mlstring x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_mlstring__ho (x_e : app_list Nat) (x_v : List mlstring) :
    True →
      from_misc_misc_app_list cv.Num (FOLDR (fun v0 v1 => app_list.Append (mlstring_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_mlstring_ (from_list from_mlstring_mlstring_mlstring x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (lab_to_target_shmem_info_num_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_lab_to_ta (from_list from_lab_to_target_lab_to_target_shmem_info_num x_v)
    (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_lab_to_ta_ho (x_e : app_list Nat) (x_v : List shmem_info_num) :
    True →
      from_misc_misc_app_list cv.Num
          (FOLDR (fun v0 v1 => app_list.Append (lab_to_target_shmem_info_num_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_lab_to_ta (from_list from_lab_to_target_lab_to_target_shmem_info_num x_v)
          (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (ffi_ffiname_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_ffi_ffina (from_list from_ffi_ffi_ffiname x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_ffi_ffina_ho (x_e : app_list Nat) (x_v : List ffiname) :
    True →
      from_misc_misc_app_list cv.Num (FOLDR (fun v0 v1 => app_list.Append (ffi_ffiname_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_ffi_ffina (from_list from_ffi_ffi_ffiname x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list cv$Num (FOLDR (λv0 v1. Append (char_enc v0) v1) x_e x_v) =
  cv_FOLDR_lam_lam_Append_char_enc_ (from_list from_char x_v) (from_misc_misc_app_list cv$Num x_e) -/
theorem FOLDR_lam_lam_Append_char_enc__ho (x_e : app_list Nat) (x_v : List char) :
    True →
      from_misc_misc_app_list cv.Num (FOLDR (fun v0 v1 => app_list.Append (char_enc v0) v1) x_e x_v) =
        cv_FOLDR_lam_lam_Append_char_enc_ (from_list from_char x_v) (from_misc_misc_app_list cv.Num x_e) := by replayed

/- HOL4: T ⇒
  from_misc_misc_app_list from_mlstring_mlstring_mlstring (FOLDL emit_symbol x_e x_v) =
  cv_FOLDL_emit_symbol_Nil
    (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num))) x_v)
    (from_misc_misc_app_list from_mlstring_mlstring_mlstring x_e) -/
theorem FOLDL_emit_symbol_Nil_ho {α : Type} [Nonempty α] (x_e : app_list mlstring) (x_v : List (α × mlstring × Nat × Nat)) (f_a : α → cv) :
    True →
      from_misc_misc_app_list from_mlstring_mlstring_mlstring (FOLDL «export».emit_symbol x_e x_v) =
        cv_FOLDL_emit_symbol_Nil
          (from_list (from_pair f_a (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num))) x_v)
          (from_misc_misc_app_list from_mlstring_mlstring_mlstring x_e) := by replayed

/- HOL4: T ⇒
  from_list from_labLang_labLang_line (FILTER not_skip x_v) =
  cv_FILTER_not_skip (from_list from_labLang_labLang_line x_v) -/
theorem FILTER_not_skip_ho (x_v : List line) :
    True →
      from_list from_labLang_labLang_line (FILTER not_skip x_v) =
        cv_FILTER_not_skip (from_list from_labLang_labLang_line x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (FILTER (λv1. case v1 of (v2,v3) => ¬EVEN v2 ∧ ¬EVEN v3) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam__ (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem FILTER_lam_pair_CASE_lam_lam___ho (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (FILTER
            (fun v1 =>
              match v1 with
              | (v2, v3) => ¬EVEN v2 ∧ ¬EVEN v3)
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam__ (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_stackLang_stackLang_store_name cv$Num)
    (FILTER (λv0. case v0 of (v1,v2) => ALOOKUP y_cs.store_to_eq v1 = SOME v2 ∧ ALOOKUP y_ds.store_to_eq v1 = SOME v2)
       x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___3 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_word_copy_word_copy_copy_state y_ds) (from_word_copy_word_copy_copy_state y_cs) -/
theorem FILTER_lam_pair_CASE_lam_lam___3_ho (y_cs : copy_state) (y_ds : copy_state) (x_v : List (store_name × Nat)) :
    True →
      from_list (from_pair from_stackLang_stackLang_store_name cv.Num)
          (FILTER
            (fun v0 =>
              match v0 with
              | (v1, v2) =>
                ALOOKUP (word_copy.recordtype.copy_state.seldef.store_to_eq y_cs) v1 = some v2 ∧
                  ALOOKUP (word_copy.recordtype.copy_state.seldef.store_to_eq y_ds) v1 = some v2)
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam___3 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
          (from_word_copy_word_copy_copy_state y_ds) (from_word_copy_word_copy_copy_state y_cs) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_stackLang_stackLang_store_name cv$Num) (FILTER (λv2. case v2 of (v3,v4) => v3 ≠ y_v0) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___2 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_stackLang_stackLang_store_name y_v0) -/
theorem FILTER_lam_pair_CASE_lam_lam___2_ho (y_v0 : store_name) (x_v : List (store_name × Nat)) :
    True →
      from_list (from_pair from_stackLang_stackLang_store_name cv.Num)
          (FILTER
            (fun v2 =>
              match v2 with
              | (v3, _) => ¬v3 = y_v0)
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam___2 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
          (from_stackLang_stackLang_store_name y_v0) := by replayed

/- HOL4: T ⇒
  from_list (from_pair from_stackLang_stackLang_store_name cv$Num)
    (FILTER (λv0. case v0 of (v1,v2) => ALOOKUP y_d2.gets_mem v1 = SOME v2) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___1 (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) x_v)
    (from_word_cse_word_cse_knowledge y_d2) -/
theorem FILTER_lam_pair_CASE_lam_lam___1_ho (y_d2 : knowledge) (x_v : List (store_name × Nat)) :
    True →
      from_list (from_pair from_stackLang_stackLang_store_name cv.Num)
          (FILTER
            (fun v0 =>
              match v0 with
              | (v1, v2) => ALOOKUP (word_cse.recordtype.knowledge.seldef.gets_mem y_d2) v1 = some v2)
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam___1 (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) x_v)
          (from_word_cse_word_cse_knowledge y_d2) := by replayed

/- HOL4:  [.]
T ⇒
  b2c
    (EVERY
       (λv1. case v1 of (v2,v3) => (let v4 = lookup v2 y_labs in case v4 of NONE => F | SOME v5 => lookup 0 v5 ≠ NONE))
       x_v) =
  cv_EVERY_lam_pair_CASE_lam_lam_LE (from_list (from_pair cv$Num from_unit) x_v)
    (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) y_labs) -/
theorem EVERY_lam_pair_CASE_lam_lam_LE_ho {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (y_labs : spt (spt α)) (x_v : List (Nat × Unit)) :
    from_to f_a t_a →
      True →
        b2c
            (EVERY
              (fun v1 =>
                match v1 with
                | (v2, _) =>
                  let v4 := lookup v2 y_labs;
                  match v4 with
                  | none => False
                  | some v5 => ¬lookup 0 v5 = none)
              x_v) =
          cv_EVERY_lam_pair_CASE_lam_lam_LE (from_list (from_pair cv.Num from_unit) x_v)
            (from_sptree_sptree_spt (from_sptree_sptree_spt f_a) y_labs) := by replayed_kernel

/- HOL4: T ⇒
  b2c (EVERY (λv0. case v0 of (v1,v2) => if is_phy_var v1 then v2 = v1 DIV 2 else T) x_v) =
  cv_EVERY_lam_pair_CASE_lam_lam_CO (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem EVERY_lam_pair_CASE_lam_lam_CO_ho (x_v : List (Nat × Nat)) :
    True →
      b2c
          (EVERY
            (fun v0 =>
              match v0 with
              | (v1, v2) => if is_phy_var v1 then v2 = v1 / 2 else True)
            x_v) =
        cv_EVERY_lam_pair_CASE_lam_lam_CO (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒ b2c (EVERY (λv4. ¬MEM v4 y_v') x_v) = cv_EVERY_lam___IN_LIST_TO_SET (from_list cv$Num x_v) (from_list cv$Num y_v') -/
theorem EVERY_lam___IN_LIST_TO_SET_ho (y_v' : List Nat) (x_v : List Nat) :
    True →
      b2c (EVERY (fun v4 => ¬IN v4 (LIST_TO_SET y_v')) x_v) =
        cv_EVERY_lam___IN_LIST_TO_SET (from_list cv.Num x_v) (from_list cv.Num y_v') := by replayed

/- HOL4: T ⇒ b2c (EVERY (λv0. y_m ≤ v0) x_v) = cv_EVERY_lam____MAP_FST_toAList_S (from_list cv$Num x_v) (cv$Num y_m) -/
theorem EVERY_lam____MAP_FST_toAList_S_ho (y_m : Nat) (x_v : List Nat) :
    True → b2c (EVERY (fun v0 => y_m ≤ v0) x_v) = cv_EVERY_lam____MAP_FST_toAList_S (from_list cv.Num x_v) (cv.Num y_m) := by replayed

/- HOL4: T ⇒
  b2c (EVERY (keep_data y_v.to_canonical) x_v) =
  cv_EVERY_keep_data_recordtype_kno (from_list cv$Num x_v) (from_word_cse_word_cse_knowledge y_v) -/
theorem EVERY_keep_data_recordtype_kno_ho (y_v : knowledge) (x_v : List Nat) :
    True →
      b2c (EVERY (keep_data (word_cse.recordtype.knowledge.seldef.to_canonical y_v)) x_v) =
        cv_EVERY_keep_data_recordtype_kno (from_list cv.Num x_v) (from_word_cse_word_cse_knowledge y_v) := by replayed

/- HOL4: from_misc_misc_app_list from_mlstring_mlstring_mlstring (words_line_word word_directive ls) =
  cv_words_line_word (from_mlstring_mlstring_mlstring word_directive) (from_list cv$Num ls) -/
theorem cv_words_line_word_thm (word_directive : mlstring) (ls : List Nat) :
    from_misc_misc_app_list from_mlstring_mlstring_mlstring (words_line_word word_directive ls) =
      cv_words_line_word (from_mlstring_mlstring_mlstring word_directive) (from_list cv.Num ls) := by replayed

/- HOL4: from_misc_misc_app_list from_mlstring_mlstring_mlstring (words_line_byte word_directive ls) =
  cv_words_line_byte (from_mlstring_mlstring_mlstring word_directive) (from_list from_word ls) -/
theorem cv_words_line_byte_thm (word_directive : mlstring) (ls : List (word (Fin 8))) :
    from_misc_misc_app_list from_mlstring_mlstring_mlstring (words_line_byte word_directive ls) =
      cv_words_line_byte (from_mlstring_mlstring_mlstring word_directive) (from_list from_word ls) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SimpSeq p1 p2) =
  cv_word_unreach_SimpSeq (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) -/
theorem cv_word_unreach_SimpSeq_thm (p1 : prog) (p2 : prog) :
    from_wordLang_wordLang_prog (SimpSeq p1 p2) =
      cv_word_unreach_SimpSeq (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Seq_assoc_right v acc) =
  cv_word_unreach_Seq_assoc_right (from_wordLang_wordLang_prog v) (from_wordLang_wordLang_prog acc) -/
theorem cv_word_unreach_Seq_assoc_right_thm (v : prog) (acc : prog) :
    from_wordLang_wordLang_prog (Seq_assoc_right v acc) =
      cv_word_unreach_Seq_assoc_right (from_wordLang_wordLang_prog v) (from_wordLang_wordLang_prog acc) := by replayed

/- HOL4: from_wordLang_wordLang_prog (remove_unreach e) = cv_word_unreach_remove_unreach (from_wordLang_wordLang_prog e) -/
theorem cv_word_unreach_remove_unreach_thm (e : prog) :
    from_wordLang_wordLang_prog (remove_unreach e) = cv_word_unreach_remove_unreach (from_wordLang_wordLang_prog e) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (merge_moves l1 l2) =
  cv_word_unreach_merge_moves (from_list (from_pair cv$Num cv$Num) l1) (from_list (from_pair cv$Num cv$Num) l2) -/
theorem cv_word_unreach_merge_moves_thm (l1 : List (Nat × Nat)) (l2 : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (merge_moves l1 l2) =
      cv_word_unreach_merge_moves (from_list (from_pair cv.Num cv.Num) l1) (from_list (from_pair cv.Num cv.Num) l2) := by replayed

/- HOL4: from_option (from_pair cv$Num (from_pair (from_list (from_pair cv$Num cv$Num)) from_wordLang_wordLang_prog))
    (dest_Seq_Move v) = cv_word_unreach_dest_Seq_Move (from_wordLang_wordLang_prog v) -/
theorem cv_word_unreach_dest_Seq_Move_thm (v : prog) :
    from_option (from_pair cv.Num (from_pair (from_list (from_pair cv.Num cv.Num)) from_wordLang_wordLang_prog))
        (dest_Seq_Move v) =
      cv_word_unreach_dest_Seq_Move (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: cv$Num v.reg_alg = cv_word_to_word_recordtype.config.seldef.reg_alg (from_word_to_word_word_to_word_config v) -/
theorem cv_word_to_word_recordtype_config_seldef_reg_alg_thm (v : word_to_word.config) :
    cv.Num (word_to_word.recordtype.config.seldef.reg_alg v) =
      cv_word_to_word_recordtype.config.seldef.reg_alg (from_word_to_word_word_to_word_config v) := by replayed

/- HOL4: from_list (from_option (from_sptree_sptree_spt cv$Num)) v.col_oracle =
  cv_word_to_word_recordtype.config.seldef.col_oracle (from_word_to_word_word_to_word_config v) -/
theorem cv_word_to_word_recordtype_config_seldef_col_oracle_thm (v : word_to_word.config) :
    from_list (from_option (from_sptree_sptree_spt cv.Num)) (word_to_word.recordtype.config.seldef.col_oracle v) =
      cv_word_to_word_recordtype.config.seldef.col_oracle (from_word_to_word_word_to_word_config v) := by replayed

/- HOL4: from_pair (from_list (from_option (from_sptree_sptree_spt cv$Num)))
    (from_list (from_option (from_sptree_sptree_spt cv$Num))) (next_n_oracle n col) =
  cv_word_to_word_next_n_oracle (cv$Num n) (from_list (from_option (from_sptree_sptree_spt cv$Num)) col) -/
theorem cv_word_to_word_next_n_oracle_thm (n : Nat) (col : List (Option (spt Nat))) :
    from_pair (from_list (from_option (from_sptree_sptree_spt cv.Num)))
        (from_list (from_option (from_sptree_sptree_spt cv.Num))) (next_n_oracle n col) =
      cv_word_to_word_next_n_oracle (cv.Num n) (from_list (from_option (from_sptree_sptree_spt cv.Num)) col) := by replayed

/- HOL4: cv$Num (stack_arg_count dest arg_count k) =
  cv_word_to_stack_stack_arg_count (from_sum cv$Num cv$Num dest) (cv$Num arg_count) (cv$Num k) -/
theorem cv_word_to_stack_stack_arg_count_thm (dest : Nat ⊕ Nat) (arg_count : Nat) (k : Nat) :
    cv.Num (stack_arg_count dest arg_count k) =
      cv_word_to_stack_stack_arg_count (from_sum cv.Num cv.Num dest) (cv.Num arg_count) (cv.Num k) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.stack_frame_size =
  cv_word_to_stack_recordtype.config.seldef.stack_frame_size (from_word_to_stack_word_to_stack_config v) -/
theorem cv_word_to_stack_recordtype_config_seldef_stack_frame_size_thm (v : word_to_stack.config) :
    from_sptree_sptree_spt cv.Num (word_to_stack.config.stack_frame_size v) =
      cv_word_to_stack_recordtype.config.seldef.stack_frame_size (from_word_to_stack_word_to_stack_config v) := by replayed

/- HOL4: cv$Num v.bitmaps_length =
  cv_word_to_stack_recordtype.config.seldef.bitmaps_length (from_word_to_stack_word_to_stack_config v) -/
theorem cv_word_to_stack_recordtype_config_seldef_bitmaps_length_thm (v : word_to_stack.config) :
    cv.Num (word_to_stack.config.bitmaps_length v) =
      cv_word_to_stack_recordtype.config.seldef.bitmaps_length (from_word_to_stack_word_to_stack_config v) := by replayed

/- HOL4: cv$Num perf_rsp = cv_word_to_stack_perf_rsp (cv$Num 0) -/
theorem cv_word_to_stack_perf_rsp_thm : cv.Num perf_rsp = cv_word_to_stack_perf_rsp (cv.Num 0) := by replayed

/- HOL4: cv$Num perf_rbp = cv_word_to_stack_perf_rbp (cv$Num 0) -/
theorem cv_word_to_stack_perf_rbp_thm : cv.Num perf_rbp = cv_word_to_stack_perf_rbp (cv.Num 0) := by replayed

/- HOL4: from_pair (from_pair (from_misc_misc_app_list cv$Num) cv$Num) cv$Num (insert_bitmap ws v) =
  cv_word_to_stack_insert_bitmap (from_list cv$Num ws) (from_pair (from_misc_misc_app_list cv$Num) cv$Num v) -/
theorem cv_word_to_stack_insert_bitmap_thm (ws : List Nat) (v : app_list Nat × Nat) :
    from_pair (from_pair (from_misc_misc_app_list cv.Num) cv.Num) cv.Num (insert_bitmap ws v) =
      cv_word_to_stack_insert_bitmap (from_list cv.Num ws) (from_pair (from_misc_misc_app_list cv.Num) cv.Num v) := by replayed

/- HOL4: cv$Num (handler_slots perf) = cv_word_to_stack_handler_slots (b2c perf) -/
theorem cv_word_to_stack_handler_slots_thm (perf : Prop) :
    cv.Num (handler_slots (decide perf)) = cv_word_to_stack_handler_slots (b2c perf) := by replayed

/- HOL4: from_sum cv$Num cv$Num (format_var k v) = cv_word_to_stack_format_var (cv$Num k) (from_option cv$Num v) -/
theorem cv_word_to_stack_format_var_thm (k : Nat) (v : Option Nat) :
    from_sum cv.Num cv.Num (format_var k v) = cv_word_to_stack_format_var (cv.Num k) (from_option cv.Num v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (push_out_if p) = cv_word_simp_push_out_if (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_push_out_if_thm (p : prog) :
    from_wordLang_wordLang_prog (push_out_if p) = cv_word_simp_push_out_if (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: word_simp_push_out_if_aux_pre p ⇒
  from_pair from_wordLang_wordLang_prog b2c (push_out_if_aux p) =
  cv_word_simp_push_out_if_aux (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_push_out_if_aux_thm (p : prog) :
    word_simp_push_out_if_aux_pre p →
      from_pair from_wordLang_wordLang_prog b2c (push_out_if_aux p) =
        cv_word_simp_push_out_if_aux (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog (dest_Seq v) =
  cv_word_simp_dest_Seq (from_wordLang_wordLang_prog v) -/
theorem cv_word_simp_dest_Seq_thm (v : prog) :
    from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog (dest_Seq v) =
      cv_word_simp_dest_Seq (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_option (from_pair from_wordLang_wordLang_prog from_int) (dest_Seq_Assign_Const n p) =
  cv_word_simp_dest_Seq_Assign_Const (cv$Num n) (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_dest_Seq_Assign_Const_thm (n : Nat) (p : prog) :
    from_option (from_pair from_wordLang_wordLang_prog from_int) (dest_Seq_Assign_Const n p) =
      cv_word_simp_dest_Seq_Assign_Const (cv.Num n) (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_option
    (from_pair from_asm_asm_cmp
       (from_pair cv$Num
          (from_pair from_asm_asm_reg_imm (from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog))))
    (dest_If v) = cv_word_simp_dest_If (from_wordLang_wordLang_prog v) -/
theorem cv_word_simp_dest_If_thm (v : prog) :
    from_option
        (from_pair from_asm_asm_cmp
          (from_pair cv.Num
            (from_pair from_asm_asm_reg_imm (from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog))))
        (dest_If v) =
      cv_word_simp_dest_If (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_option
    (from_pair cv$Num (from_pair from_int (from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog)))
    (dest_If_Eq_Imm p) = cv_word_simp_dest_If_Eq_Imm (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_dest_If_Eq_Imm_thm (p : prog) :
    from_option
        (from_pair cv.Num (from_pair from_int (from_pair from_wordLang_wordLang_prog from_wordLang_wordLang_prog)))
        (dest_If_Eq_Imm p) =
      cv_word_simp_dest_If_Eq_Imm (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (const_fp_move_cs v v0 cs) =
  cv_word_simp_const_fp_move_cs (from_list (from_pair cv$Num cv$Num) v) (from_sptree_sptree_spt f_a v0)
    (from_sptree_sptree_spt f_a cs) -/
theorem cv_word_simp_const_fp_move_cs_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (Nat × Nat)) (v0 : spt α) (cs : spt α) :
    from_sptree_sptree_spt f_a (const_fp_move_cs v v0 cs) =
      cv_word_simp_const_fp_move_cs (from_list (from_pair cv.Num cv.Num) v) (from_sptree_sptree_spt f_a v0)
        (from_sptree_sptree_spt f_a cs) := by replayed

/- HOL4: from_wordLang_wordLang_prog (three_to_two_reg v) = cv_word_inst_three_to_two_reg (from_wordLang_wordLang_prog v) -/
theorem cv_word_inst_three_to_two_reg_thm (v : prog) :
    from_wordLang_wordLang_prog (three_to_two_reg v) = cv_word_inst_three_to_two_reg (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (three_to_two_reg_prog b prog) =
  cv_word_inst_three_to_two_reg_prog (b2c b) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_inst_three_to_two_reg_prog_thm (b : Prop) (prog : wordLang.prog) :
    from_wordLang_wordLang_prog (three_to_two_reg_prog b prog) =
      cv_word_inst_three_to_two_reg_prog (b2c b) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: from_list from_wordLang_wordLang_exp (pull_ops op v acc) =
  cv_word_inst_pull_ops (from_asm_asm_binop op) (from_list from_wordLang_wordLang_exp v)
    (from_list from_wordLang_wordLang_exp acc) -/
theorem cv_word_inst_pull_ops_thm (op : binop) (v : List wordLang.exp) (acc : List wordLang.exp) :
    from_list from_wordLang_wordLang_exp (pull_ops op v acc) =
      cv_word_inst_pull_ops (from_asm_asm_binop op) (from_list from_wordLang_wordLang_exp v)
        (from_list from_wordLang_wordLang_exp acc) := by replayed

/- HOL4: b2c (is_Lookup_CurrHeap v) = cv_word_inst_is_Lookup_CurrHeap (from_wordLang_wordLang_exp v) -/
theorem cv_word_inst_is_Lookup_CurrHeap_thm (v : wordLang.exp) :
    b2c (is_Lookup_CurrHeap v) = cv_word_inst_is_Lookup_CurrHeap (from_wordLang_wordLang_exp v) := by replayed

/- HOL4: from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (word_cseInst data v) =
  cv_word_cse_word_cseInst (from_word_cse_word_cse_knowledge data) (from_asm_asm_inst v) -/
theorem cv_word_cse_word_cseInst_thm (data : knowledge) (v : inst) :
    from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (word_cseInst data v) =
      cv_word_cse_word_cseInst (from_word_cse_word_cse_knowledge data) (from_asm_asm_inst v) := by replayed

/- HOL4: word_cse_word_cse_pre data v ⇒
  from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (word_cse data v) =
  cv_word_cse_word_cse (from_word_cse_word_cse_knowledge data) (from_wordLang_wordLang_prog v) -/
theorem cv_word_cse_word_cse_thm (data : knowledge) (v : prog) :
    word_cse_word_cse_pre data v →
      from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (word_cse data v) =
        cv_word_cse_word_cse (from_word_cse_word_cse_knowledge data) (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (word_common_subexp_elim prog) =
  cv_word_cse_word_common_subexp_elim (from_wordLang_wordLang_prog prog) -/
theorem cv_word_cse_word_common_subexp_elim_thm (prog : wordLang.prog) :
    from_wordLang_wordLang_prog (word_common_subexp_elim prog) =
      cv_word_cse_word_common_subexp_elim (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: cv$Num (shiftToNum v) = cv_word_cse_shiftToNum (from_ast_ast_shift v) -/
theorem cv_word_cse_shiftToNum_thm (v : shift) :
    cv.Num (shiftToNum v) = cv_word_cse_shiftToNum (from_ast_ast_shift v) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (register_reads data v) =
  cv_word_cse_register_reads (from_word_cse_word_cse_knowledge data) (from_list cv$Num v) -/
theorem cv_word_cse_register_reads_thm (data : knowledge) (v : List Nat) :
    from_word_cse_word_cse_knowledge (register_reads data v) =
      cv_word_cse_register_reads (from_word_cse_word_cse_knowledge data) (from_list cv.Num v) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (register_read data r) =
  cv_word_cse_register_read (from_word_cse_word_cse_knowledge data) (cv$Num r) -/
theorem cv_word_cse_register_read_thm (data : knowledge) (r : Nat) :
    from_word_cse_word_cse_knowledge (register_read data r) =
      cv_word_cse_register_read (from_word_cse_word_cse_knowledge data) (cv.Num r) := by replayed

/- HOL4: from_list cv$Num (regImmToNumList v) = cv_word_cse_regImmToNumList (from_asm_asm_reg_imm v) -/
theorem cv_word_cse_regImmToNumList_thm (v : reg_imm) :
    from_list cv.Num (regImmToNumList v) = cv_word_cse_regImmToNumList (from_asm_asm_reg_imm v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.to_latest =
  cv_word_cse_recordtype.knowledge.seldef.to_latest (from_word_cse_word_cse_knowledge v) -/
theorem cv_word_cse_recordtype_knowledge_seldef_to_latest_thm (v : knowledge) :
    from_sptree_sptree_spt cv.Num (word_cse.recordtype.knowledge.seldef.to_latest v) =
      cv_word_cse_recordtype.knowledge.seldef.to_latest (from_word_cse_word_cse_knowledge v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.to_canonical =
  cv_word_cse_recordtype.knowledge.seldef.to_canonical (from_word_cse_word_cse_knowledge v) -/
theorem cv_word_cse_recordtype_knowledge_seldef_to_canonical_thm (v : knowledge) :
    from_sptree_sptree_spt cv.Num (word_cse.recordtype.knowledge.seldef.to_canonical v) =
      cv_word_cse_recordtype.knowledge.seldef.to_canonical (from_word_cse_word_cse_knowledge v) := by replayed

/- HOL4: from_balanced_map_balanced_map_balanced_map (from_list cv$Num) cv$Num v.loads_mem =
  cv_word_cse_recordtype.knowledge.seldef.loads_mem (from_word_cse_word_cse_knowledge v) -/
theorem cv_word_cse_recordtype_knowledge_seldef_loads_mem_thm (v : knowledge) :
    from_balanced_map_balanced_map_balanced_map (from_list cv.Num) cv.Num
        (word_cse.recordtype.knowledge.seldef.loads_mem v) =
      cv_word_cse_recordtype.knowledge.seldef.loads_mem (from_word_cse_word_cse_knowledge v) := by replayed

/- HOL4: from_balanced_map_balanced_map_balanced_map (from_list cv$Num) cv$Num v.instrs_mem =
  cv_word_cse_recordtype.knowledge.seldef.instrs_mem (from_word_cse_word_cse_knowledge v) -/
theorem cv_word_cse_recordtype_knowledge_seldef_instrs_mem_thm (v : knowledge) :
    from_balanced_map_balanced_map_balanced_map (from_list cv.Num) cv.Num
        (word_cse.recordtype.knowledge.seldef.instrs_mem v) =
      cv_word_cse_recordtype.knowledge.seldef.instrs_mem (from_word_cse_word_cse_knowledge v) := by replayed

/- HOL4: from_list (from_pair from_stackLang_stackLang_store_name cv$Num) v.gets_mem =
  cv_word_cse_recordtype.knowledge.seldef.gets_mem (from_word_cse_word_cse_knowledge v) -/
theorem cv_word_cse_recordtype_knowledge_seldef_gets_mem_thm (v : knowledge) :
    from_list (from_pair from_stackLang_stackLang_store_name cv.Num) (word_cse.recordtype.knowledge.seldef.gets_mem v) =
      cv_word_cse_recordtype.knowledge.seldef.gets_mem (from_word_cse_word_cse_knowledge v) := by replayed

/- HOL4: from_list cv$Num (OpCurrHeapToNumList op r2) = cv_word_cse_OpCurrHeapToNumList (from_asm_asm_binop op) (cv$Num r2) -/
theorem cv_word_cse_OpCurrHeapToNumList_thm (op : binop) (r2 : Nat) :
    from_list cv.Num (OpCurrHeapToNumList op r2) = cv_word_cse_OpCurrHeapToNumList (from_asm_asm_binop op) (cv.Num r2) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (merge_data d1 d2) =
  cv_word_cse_merge_data (from_word_cse_word_cse_knowledge d1) (from_word_cse_word_cse_knowledge d2) -/
theorem cv_word_cse_merge_data_thm (d1 : knowledge) (d2 : knowledge) :
    from_word_cse_word_cse_knowledge (merge_data d1 d2) =
      cv_word_cse_merge_data (from_word_cse_word_cse_knowledge d1) (from_word_cse_word_cse_knowledge d2) := by replayed

/- HOL4: cv$Num (memOpToNum v) = cv_word_cse_memOpToNum (from_asm_asm_memop v) -/
theorem cv_word_cse_memOpToNum_thm (v : memop) :
    cv.Num (memOpToNum v) = cv_word_cse_memOpToNum (from_asm_asm_memop v) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (map_insert v m) =
  cv_word_cse_map_insert (from_list (from_pair cv$Num f_a) v) (from_sptree_sptree_spt f_a m) -/
theorem cv_word_cse_map_insert_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (Nat × α)) (m : spt α) :
    from_sptree_sptree_spt f_a (map_insert v m) =
      cv_word_cse_map_insert (from_list (from_pair cv.Num f_a) v) (from_sptree_sptree_spt f_a m) := by replayed

/- HOL4: from_list cv$Num (loadToNumList op a ofs) =
  cv_word_cse_loadToNumList (from_asm_asm_memop op) (cv$Num a) (from_int ofs) -/
theorem cv_word_cse_loadToNumList_thm (op : memop) (a : Nat) (ofs : Int) :
    from_list cv.Num (loadToNumList op a ofs) =
      cv_word_cse_loadToNumList (from_asm_asm_memop op) (cv.Num a) (from_int ofs) := by replayed

/- HOL4: from_ternaryComparisons_ternaryComparisons_ordering (listCmp v0 v) =
  cv_word_cse_listCmp (from_list cv$Num v0) (from_list cv$Num v) -/
theorem cv_word_cse_listCmp_thm (v0 : List Nat) (v : List Nat) :
    from_ternaryComparisons_ternaryComparisons_ordering (listCmp v0 v) =
      cv_word_cse_listCmp (from_list cv.Num v0) (from_list cv.Num v) := by replayed

/- HOL4: b2c (keep_data canon write_to_reg) = cv_word_cse_keep_data (from_sptree_sptree_spt f_a canon) (cv$Num write_to_reg) -/
theorem cv_word_cse_keep_data_thm {α : Type} [Nonempty α] (canon : spt α) (write_to_reg : Nat) (f_a : α → cv) :
    b2c (keep_data canon write_to_reg) = cv_word_cse_keep_data (from_sptree_sptree_spt f_a canon) (cv.Num write_to_reg) := by replayed

/- HOL4: b2c (is_store v) = cv_word_cse_is_store (from_asm_asm_memop v) -/
theorem cv_word_cse_is_store_thm (v : memop) :
    b2c (is_store v) = cv_word_cse_is_store (from_asm_asm_memop v) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (invalidate_regs data v) =
  cv_word_cse_invalidate_regs (from_word_cse_word_cse_knowledge data) (from_list cv$Num v) -/
theorem cv_word_cse_invalidate_regs_thm (data : knowledge) (v : List Nat) :
    from_word_cse_word_cse_knowledge (invalidate_regs data v) =
      cv_word_cse_invalidate_regs (from_word_cse_word_cse_knowledge data) (from_list cv.Num v) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (invalidate_data data write_to_reg) =
  cv_word_cse_invalidate_data (from_word_cse_word_cse_knowledge data) (cv$Num write_to_reg) -/
theorem cv_word_cse_invalidate_data_thm (data : knowledge) (write_to_reg : Nat) :
    from_word_cse_word_cse_knowledge (invalidate_data data write_to_reg) =
      cv_word_cse_invalidate_data (from_word_cse_word_cse_knowledge data) (cv.Num write_to_reg) := by replayed

/- HOL4: cv$Num (intToNum i) = cv_word_cse_intToNum (from_int i) -/
theorem cv_word_cse_intToNum_thm (i : Int) : cv.Num (intToNum i) = cv_word_cse_intToNum (from_int i) := by replayed

/- HOL4: from_list cv$Num (instToNumList v) = cv_word_cse_instToNumList (from_asm_asm_inst v) -/
theorem cv_word_cse_instToNumList_thm (v : inst) :
    from_list cv.Num (instToNumList v) = cv_word_cse_instToNumList (from_asm_asm_inst v) := by replayed

/- HOL4: from_list cv$Num (fpWrites v) = cv_word_cse_fpWrites (from_asm_asm_fp v) -/
theorem cv_word_cse_fpWrites_thm (v : fp) :
    from_list cv.Num (fpWrites v) = cv_word_cse_fpWrites (from_asm_asm_fp v) := by replayed

/- HOL4: from_list cv$Num (fpToNumList v) = cv_word_cse_fpToNumList (from_asm_asm_fp v) -/
theorem cv_word_cse_fpToNumList_thm (v : fp) :
    from_list cv.Num (fpToNumList v) = cv_word_cse_fpToNumList (from_asm_asm_fp v) := by replayed

/- HOL4: cv$Num (firstRegOfArith v) = cv_word_cse_firstRegOfArith (from_asm_asm_arith v) -/
theorem cv_word_cse_firstRegOfArith_thm (v : asm.arith) :
    cv.Num (firstRegOfArith v) = cv_word_cse_firstRegOfArith (from_asm_asm_arith v) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge empty_data = cv_word_cse_empty_data (cv$Num 0) -/
theorem cv_word_cse_empty_data_thm :
    from_word_cse_word_cse_knowledge empty_data = cv_word_cse_empty_data (cv.Num 0) := by replayed

/- HOL4: from_option cv$Num (dest_Var v) = cv_word_cse_dest_Var (from_wordLang_wordLang_exp v) -/
theorem cv_word_cse_dest_Var_thm (v : wordLang.exp) :
    from_option cv.Num (dest_Var v) = cv_word_cse_dest_Var (from_wordLang_wordLang_exp v) := by replayed

/- HOL4: cv$Num (canonicalRegs data r) = cv_word_cse_canonicalRegs (from_word_cse_word_cse_knowledge data) (cv$Num r) -/
theorem cv_word_cse_canonicalRegs_thm (data : knowledge) (r : Nat) :
    cv.Num (canonicalRegs data r) = cv_word_cse_canonicalRegs (from_word_cse_word_cse_knowledge data) (cv.Num r) := by replayed

/- HOL4: cv$Num (canonicalRegs' avoid data r) =
  cv_word_cse_canonicalRegs' (cv$Num avoid) (from_word_cse_word_cse_knowledge data) (cv$Num r) -/
theorem cv_word_cse_canonicalRegs'_thm (avoid : Nat) (data : knowledge) (r : Nat) :
    cv.Num (canonicalRegs' avoid data r) =
      cv_word_cse_canonicalRegs' (cv.Num avoid) (from_word_cse_word_cse_knowledge data) (cv.Num r) := by replayed

/- HOL4: from_list cv$Num (canonicalMultRegs data regs) =
  cv_word_cse_canonicalMultRegs (from_word_cse_word_cse_knowledge data) (from_list cv$Num regs) -/
theorem cv_word_cse_canonicalMultRegs_thm (data : knowledge) (regs : List Nat) :
    from_list cv.Num (canonicalMultRegs data regs) =
      cv_word_cse_canonicalMultRegs (from_word_cse_word_cse_knowledge data) (from_list cv.Num regs) := by replayed

/- HOL4: from_word_cse_word_cse_knowledge (canonicalMoveRegs data moves) =
  cv_word_cse_canonicalMoveRegs (from_word_cse_word_cse_knowledge data) (from_list (from_pair cv$Num cv$Num) moves) -/
theorem cv_word_cse_canonicalMoveRegs_thm (data : knowledge) (moves : List (Nat × Nat)) :
    from_word_cse_word_cse_knowledge (canonicalMoveRegs data moves) =
      cv_word_cse_canonicalMoveRegs (from_word_cse_word_cse_knowledge data) (from_list (from_pair cv.Num cv.Num) moves) := by replayed

/- HOL4: from_asm_asm_reg_imm (canonicalImmReg data v) =
  cv_word_cse_canonicalImmReg (from_word_cse_word_cse_knowledge data) (from_asm_asm_reg_imm v) -/
theorem cv_word_cse_canonicalImmReg_thm (data : knowledge) (v : reg_imm) :
    from_asm_asm_reg_imm (canonicalImmReg data v) =
      cv_word_cse_canonicalImmReg (from_word_cse_word_cse_knowledge data) (from_asm_asm_reg_imm v) := by replayed

/- HOL4: from_asm_asm_reg_imm (canonicalImmReg' avoid data v) =
  cv_word_cse_canonicalImmReg' (cv$Num avoid) (from_word_cse_word_cse_knowledge data) (from_asm_asm_reg_imm v) -/
theorem cv_word_cse_canonicalImmReg'_thm (avoid : Nat) (data : knowledge) (v : reg_imm) :
    from_asm_asm_reg_imm (canonicalImmReg' avoid data v) =
      cv_word_cse_canonicalImmReg' (cv.Num avoid) (from_word_cse_word_cse_knowledge data) (from_asm_asm_reg_imm v) := by replayed

/- HOL4: from_asm_asm_fp (canonicalFp data v) =
  cv_word_cse_canonicalFp (from_word_cse_word_cse_knowledge data) (from_asm_asm_fp v) -/
theorem cv_word_cse_canonicalFp_thm (data : knowledge) (v : fp) :
    from_asm_asm_fp (canonicalFp data v) =
      cv_word_cse_canonicalFp (from_word_cse_word_cse_knowledge data) (from_asm_asm_fp v) := by replayed

/- HOL4: from_asm_asm_arith (canonicalArith data v) =
  cv_word_cse_canonicalArith (from_word_cse_word_cse_knowledge data) (from_asm_asm_arith v) -/
theorem cv_word_cse_canonicalArith_thm (data : knowledge) (v : asm.arith) :
    from_asm_asm_arith (canonicalArith data v) =
      cv_word_cse_canonicalArith (from_word_cse_word_cse_knowledge data) (from_asm_asm_arith v) := by replayed

/- HOL4: b2c (can_mem_arith v) = cv_word_cse_can_mem_arith (from_asm_asm_arith v) -/
theorem cv_word_cse_can_mem_arith_thm (v : asm.arith) :
    b2c (can_mem_arith v) = cv_word_cse_can_mem_arith (from_asm_asm_arith v) := by replayed

/- HOL4:  [.]
from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a (bm_inter_eq m1 m2) =
  cv_word_cse_bm_inter_eq (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a m1)
    (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a m2) -/
theorem cv_word_cse_bm_inter_eq_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (m1 : balanced_map (List Nat) α) (m2 : balanced_map (List Nat) α) :
    from_to f_a t_a →
      from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a (bm_inter_eq m1 m2) =
        cv_word_cse_bm_inter_eq (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a m1)
          (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a m2) := by replayed

/- HOL4:  [.]
from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a (bm_inter_eq_acc m2 v acc) =
  cv_word_cse_bm_inter_eq_acc (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a m2)
    (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a v)
    (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a acc) -/
theorem cv_word_cse_bm_inter_eq_acc_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (m2 : balanced_map (List Nat) α) (v : balanced_map (List Nat) α) (acc : balanced_map (List Nat) α) :
    from_to f_a t_a →
      from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a (bm_inter_eq_acc m2 v acc) =
        cv_word_cse_bm_inter_eq_acc (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a m2)
          (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a v)
          (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a acc) := by replayed

/- HOL4: from_list cv$Num (arithWrites v) = cv_word_cse_arithWrites (from_asm_asm_arith v) -/
theorem cv_word_cse_arithWrites_thm (v : asm.arith) :
    from_list cv.Num (arithWrites v) = cv_word_cse_arithWrites (from_asm_asm_arith v) := by replayed

/- HOL4: from_list cv$Num (arithToNumList v) = cv_word_cse_arithToNumList (from_asm_asm_arith v) -/
theorem cv_word_cse_arithToNumList_thm (v : asm.arith) :
    from_list cv.Num (arithToNumList v) = cv_word_cse_arithToNumList (from_asm_asm_arith v) := by replayed

/- HOL4: from_list cv$Num (arithReads v) = cv_word_cse_arithReads (from_asm_asm_arith v) -/
theorem cv_word_cse_arithReads_thm (v : asm.arith) :
    from_list cv.Num (arithReads v) = cv_word_cse_arithReads (from_asm_asm_arith v) := by replayed

/- HOL4: cv$Num (arithOpToNum v) = cv_word_cse_arithOpToNum (from_asm_asm_binop v) -/
theorem cv_word_cse_arithOpToNum_thm (v : binop) :
    cv.Num (arithOpToNum v) = cv_word_cse_arithOpToNum (from_asm_asm_binop v) := by replayed

/- HOL4: from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_load_aux data r i x) =
  cv_word_cse_add_to_load_aux (from_word_cse_word_cse_knowledge data) (cv$Num r) (from_list cv$Num i)
    (from_wordLang_wordLang_prog x) -/
theorem cv_word_cse_add_to_load_aux_thm (data : knowledge) (r : Nat) (i : List Nat) (x : prog) :
    from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_load_aux data r i x) =
      cv_word_cse_add_to_load_aux (from_word_cse_word_cse_knowledge data) (cv.Num r) (from_list cv.Num i)
        (from_wordLang_wordLang_prog x) := by replayed

/- HOL4: from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data data r adjusted x) =
  cv_word_cse_add_to_data (from_word_cse_word_cse_knowledge data) (cv$Num r) (from_asm_asm_inst adjusted)
    (from_asm_asm_inst x) -/
theorem cv_word_cse_add_to_data_thm (data : knowledge) (r : Nat) (adjusted : inst) (x : inst) :
    from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data data r adjusted x) =
      cv_word_cse_add_to_data (from_word_cse_word_cse_knowledge data) (cv.Num r) (from_asm_asm_inst adjusted)
        (from_asm_asm_inst x) := by replayed

/- HOL4: from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data_const data r w) =
  cv_word_cse_add_to_data_const (from_word_cse_word_cse_knowledge data) (cv$Num r) (from_int w) -/
theorem cv_word_cse_add_to_data_const_thm (data : knowledge) (r : Nat) (w : Int) :
    from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data_const data r w) =
      cv_word_cse_add_to_data_const (from_word_cse_word_cse_knowledge data) (cv.Num r) (from_int w) := by replayed

/- HOL4: from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data_aux data r i x) =
  cv_word_cse_add_to_data_aux (from_word_cse_word_cse_knowledge data) (cv$Num r) (from_list cv$Num i)
    (from_wordLang_wordLang_prog x) -/
theorem cv_word_cse_add_to_data_aux_thm (data : knowledge) (r : Nat) (i : List Nat) (x : prog) :
    from_pair from_word_cse_word_cse_knowledge from_wordLang_wordLang_prog (add_to_data_aux data r i x) =
      cv_word_cse_add_to_data_aux (from_word_cse_word_cse_knowledge data) (cv.Num r) (from_list cv.Num i)
        (from_wordLang_wordLang_prog x) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state (set_store_eq cs s y) =
  cv_word_copy_set_store_eq (from_word_copy_word_copy_copy_state cs) (from_stackLang_stackLang_store_name s) (cv$Num y) -/
theorem cv_word_copy_set_store_eq_thm (cs : copy_state) (s : store_name) (y : Nat) :
    from_word_copy_word_copy_copy_state (set_store_eq cs s y) =
      cv_word_copy_set_store_eq (from_word_copy_word_copy_copy_state cs) (from_stackLang_stackLang_store_name s)
        (cv.Num y) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state (set_eq cs x y) =
  cv_word_copy_set_eq (from_word_copy_word_copy_copy_state cs) (cv$Num x) (cv$Num y) -/
theorem cv_word_copy_set_eq_thm (cs : copy_state) (x : Nat) (y : Nat) :
    from_word_copy_word_copy_copy_state (set_eq cs x y) =
      cv_word_copy_set_eq (from_word_copy_word_copy_copy_state cs) (cv.Num x) (cv.Num y) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state (remove_eqs cs v) =
  cv_word_copy_remove_eqs (from_word_copy_word_copy_copy_state cs) (from_list cv$Num v) -/
theorem cv_word_copy_remove_eqs_thm (cs : copy_state) (v : List Nat) :
    from_word_copy_word_copy_copy_state (remove_eqs cs v) =
      cv_word_copy_remove_eqs (from_word_copy_word_copy_copy_state cs) (from_list cv.Num v) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state (remove_eq cs v) =
  cv_word_copy_remove_eq (from_word_copy_word_copy_copy_state cs) (cv$Num v) -/
theorem cv_word_copy_remove_eq_thm (cs : copy_state) (v : Nat) :
    from_word_copy_word_copy_copy_state (remove_eq cs v) =
      cv_word_copy_remove_eq (from_word_copy_word_copy_copy_state cs) (cv.Num v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.to_eq =
  cv_word_copy_recordtype.copy_state.seldef.to_eq (from_word_copy_word_copy_copy_state v) -/
theorem cv_word_copy_recordtype_copy_state_seldef_to_eq_thm (v : copy_state) :
    from_sptree_sptree_spt cv.Num (word_copy.recordtype.copy_state.seldef.to_eq v) =
      cv_word_copy_recordtype.copy_state.seldef.to_eq (from_word_copy_word_copy_copy_state v) := by replayed

/- HOL4: from_list (from_pair from_stackLang_stackLang_store_name cv$Num) v.store_to_eq =
  cv_word_copy_recordtype.copy_state.seldef.store_to_eq (from_word_copy_word_copy_copy_state v) -/
theorem cv_word_copy_recordtype_copy_state_seldef_store_to_eq_thm (v : copy_state) :
    from_list (from_pair from_stackLang_stackLang_store_name cv.Num)
        (word_copy.recordtype.copy_state.seldef.store_to_eq v) =
      cv_word_copy_recordtype.copy_state.seldef.store_to_eq (from_word_copy_word_copy_copy_state v) := by replayed

/- HOL4: cv$Num v.next = cv_word_copy_recordtype.copy_state.seldef.next (from_word_copy_word_copy_copy_state v) -/
theorem cv_word_copy_recordtype_copy_state_seldef_next_thm (v : copy_state) :
    cv.Num (word_copy.recordtype.copy_state.seldef.next v) =
      cv_word_copy_recordtype.copy_state.seldef.next (from_word_copy_word_copy_copy_state v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.from_eq =
  cv_word_copy_recordtype.copy_state.seldef.from_eq (from_word_copy_word_copy_copy_state v) -/
theorem cv_word_copy_recordtype_copy_state_seldef_from_eq_thm (v : copy_state) :
    from_sptree_sptree_spt cv.Num (word_copy.recordtype.copy_state.seldef.from_eq v) =
      cv_word_copy_recordtype.copy_state.seldef.from_eq (from_word_copy_word_copy_copy_state v) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state (merge_eqs cs ds) =
  cv_word_copy_merge_eqs (from_word_copy_word_copy_copy_state cs) (from_word_copy_word_copy_copy_state ds) -/
theorem cv_word_copy_merge_eqs_thm (cs : copy_state) (ds : copy_state) :
    from_word_copy_word_copy_copy_state (merge_eqs cs ds) =
      cv_word_copy_merge_eqs (from_word_copy_word_copy_copy_state cs) (from_word_copy_word_copy_copy_state ds) := by replayed

/- HOL4: from_option cv$Num (lookup_store_eq cs s) =
  cv_word_copy_lookup_store_eq (from_word_copy_word_copy_copy_state cs) (from_stackLang_stackLang_store_name s) -/
theorem cv_word_copy_lookup_store_eq_thm (cs : copy_state) (s : store_name) :
    from_option cv.Num (lookup_store_eq cs s) =
      cv_word_copy_lookup_store_eq (from_word_copy_word_copy_copy_state cs) (from_stackLang_stackLang_store_name s) := by replayed

/- HOL4: cv$Num (lookup_eq cs v) = cv_word_copy_lookup_eq (from_word_copy_word_copy_copy_state cs) (cv$Num v) -/
theorem cv_word_copy_lookup_eq_thm (cs : copy_state) (v : Nat) :
    cv.Num (lookup_eq cs v) = cv_word_copy_lookup_eq (from_word_copy_word_copy_copy_state cs) (cv.Num v) := by replayed

/- HOL4: from_asm_asm_reg_imm (lookup_eq_imm cs vi) =
  cv_word_copy_lookup_eq_imm (from_word_copy_word_copy_copy_state cs) (from_asm_asm_reg_imm vi) -/
theorem cv_word_copy_lookup_eq_imm_thm (cs : copy_state) (vi : reg_imm) :
    from_asm_asm_reg_imm (lookup_eq_imm cs vi) =
      cv_word_copy_lookup_eq_imm (from_word_copy_word_copy_copy_state cs) (from_asm_asm_reg_imm vi) := by replayed

/- HOL4: from_word_copy_word_copy_copy_state empty_eq = cv_word_copy_empty_eq (cv$Num 0) -/
theorem cv_word_copy_empty_eq_thm :
    from_word_copy_word_copy_copy_state empty_eq = cv_word_copy_empty_eq (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (copy_prop e) = cv_word_copy_copy_prop (from_wordLang_wordLang_prog e) -/
theorem cv_word_copy_copy_prop_thm (e : prog) :
    from_wordLang_wordLang_prog (copy_prop e) = cv_word_copy_copy_prop (from_wordLang_wordLang_prog e) := by replayed

/- HOL4: from_wordLang_wordLang_exp (copy_prop_share exp cs) =
  cv_word_copy_copy_prop_share (from_wordLang_wordLang_exp exp) (from_word_copy_word_copy_copy_state cs) -/
theorem cv_word_copy_copy_prop_share_thm (exp : wordLang.exp) (cs : copy_state) :
    from_wordLang_wordLang_exp (copy_prop_share exp cs) =
      cv_word_copy_copy_prop_share (from_wordLang_wordLang_exp exp) (from_word_copy_word_copy_copy_state cs) := by replayed

/- HOL4: word_copy_copy_prop_prog_pre v cs ⇒
  from_pair from_wordLang_wordLang_prog from_word_copy_word_copy_copy_state (copy_prop_prog v cs) =
  cv_word_copy_copy_prop_prog (from_wordLang_wordLang_prog v) (from_word_copy_word_copy_copy_state cs) -/
theorem cv_word_copy_copy_prop_prog_thm (v : prog) (cs : copy_state) :
    word_copy_copy_prop_prog_pre v cs →
      from_pair from_wordLang_wordLang_prog from_word_copy_word_copy_copy_state (copy_prop_prog v cs) =
        cv_word_copy_copy_prop_prog (from_wordLang_wordLang_prog v) (from_word_copy_word_copy_copy_state cs) := by replayed

/- HOL4: from_pair (from_list (from_pair cv$Num cv$Num)) from_word_copy_word_copy_copy_state (copy_prop_move v cs) =
  cv_word_copy_copy_prop_move (from_list (from_pair cv$Num cv$Num) v) (from_word_copy_word_copy_copy_state cs) -/
theorem cv_word_copy_copy_prop_move_thm (v : List (Nat × Nat)) (cs : copy_state) :
    from_pair (from_list (from_pair cv.Num cv.Num)) from_word_copy_word_copy_copy_state (copy_prop_move v cs) =
      cv_word_copy_copy_prop_move (from_list (from_pair cv.Num cv.Num) v) (from_word_copy_word_copy_copy_state cs) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog from_word_copy_word_copy_copy_state (copy_prop_inst v cs) =
  cv_word_copy_copy_prop_inst (from_asm_asm_inst v) (from_word_copy_word_copy_copy_state cs) -/
theorem cv_word_copy_copy_prop_inst_thm (v : inst) (cs : copy_state) :
    from_pair from_wordLang_wordLang_prog from_word_copy_word_copy_copy_state (copy_prop_inst v cs) =
      cv_word_copy_copy_prop_inst (from_asm_asm_inst v) (from_word_copy_word_copy_copy_state cs) := by replayed

/- HOL4: cv$Num (total_colour col x) = cv_word_alloc_total_colour (from_sptree_sptree_spt cv$Num col) (cv$Num x) -/
theorem cv_word_alloc_total_colour_thm (col : spt Nat) (x : Nat) :
    cv.Num (total_colour col x) = cv_word_alloc_total_colour (from_sptree_sptree_spt cv.Num col) (cv.Num x) := by replayed

/- HOL4: cv$Num (option_lookup t v) = cv_word_alloc_option_lookup (from_sptree_sptree_spt cv$Num t) (cv$Num v) -/
theorem cv_word_alloc_option_lookup_thm (t : spt Nat) (v : Nat) :
    cv.Num (option_lookup t v) = cv_word_alloc_option_lookup (from_sptree_sptree_spt cv.Num t) (cv.Num v) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (numset_list_insert v t) =
  cv_word_alloc_numset_list_insert (from_list cv$Num v) (from_sptree_sptree_spt from_unit t) -/
theorem cv_word_alloc_numset_list_insert_thm (v : List Nat) (t : spt Unit) :
    from_sptree_sptree_spt from_unit (numset_list_insert v t) =
      cv_word_alloc_numset_list_insert (from_list cv.Num v) (from_sptree_sptree_spt from_unit t) := by replayed

/- HOL4: from_pair cv$Num (from_pair (from_sptree_sptree_spt cv$Num) cv$Num) (next_var_rename v ssa na) =
  cv_word_alloc_next_var_rename (cv$Num v) (from_sptree_sptree_spt cv$Num ssa) (cv$Num na) -/
theorem cv_word_alloc_next_var_rename_thm (v : Nat) (ssa : spt Nat) (na : Nat) :
    from_pair cv.Num (from_pair (from_sptree_sptree_spt cv.Num) cv.Num) (next_var_rename v ssa na) =
      cv_word_alloc_next_var_rename (cv.Num v) (from_sptree_sptree_spt cv.Num ssa) (cv.Num na) := by replayed

/- HOL4: from_pair (from_list cv$Num) (from_pair (from_sptree_sptree_spt cv$Num) cv$Num) (list_next_var_rename v ssa na) =
  cv_word_alloc_list_next_var_rename (from_list cv$Num v) (from_sptree_sptree_spt cv$Num ssa) (cv$Num na) -/
theorem cv_word_alloc_list_next_var_rename_thm (v : List Nat) (ssa : spt Nat) (na : Nat) :
    from_pair (from_list cv.Num) (from_pair (from_sptree_sptree_spt cv.Num) cv.Num) (list_next_var_rename v ssa na) =
      cv_word_alloc_list_next_var_rename (from_list cv.Num v) (from_sptree_sptree_spt cv.Num ssa) (cv.Num na) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (heu_merge_call t1 t2) =
  cv_word_alloc_heu_merge_call (from_sptree_sptree_spt from_unit t1) (from_sptree_sptree_spt from_unit t2) -/
theorem cv_word_alloc_heu_merge_call_thm (t1 : spt Unit) (t2 : spt Unit) :
    from_sptree_sptree_spt from_unit (heu_merge_call t1 t2) =
      cv_word_alloc_heu_merge_call (from_sptree_sptree_spt from_unit t1) (from_sptree_sptree_spt from_unit t2) := by replayed

/- HOL4: from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) (heu_max v0 v) =
  cv_word_alloc_heu_max (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) v0)
    (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) v) -/
theorem cv_word_alloc_heu_max_thm (v0 : Nat × Nat × Nat × Nat × Nat) (v : Nat × Nat × Nat × Nat × Nat) :
    from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) (heu_max v0 v) =
      cv_word_alloc_heu_max (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) v0)
        (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (heu_max_all t1 t2) =
  cv_word_alloc_heu_max_all
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t1)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t2) -/
theorem cv_word_alloc_heu_max_all_thm (t1 : spt (Nat × Nat × Nat × Nat × Nat)) (t2 : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (heu_max_all t1 t2) =
      cv_word_alloc_heu_max_all
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t1)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t2) := by replayed

/- HOL4: cv$Num (get_spillcost v istail) =
  cv_word_alloc_get_spillcost (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) v)
    (b2c istail) -/
theorem cv_word_alloc_get_spillcost_thm (v : Nat × Nat × Nat × Nat × Nat) (istail : Prop) :
    cv.Num (get_spillcost v istail) =
      cv_word_alloc_get_spillcost (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) v)
        (b2c istail) := by replayed

/- HOL4: (word_alloc_get_live_exp_pre v ⇒
   from_sptree_sptree_spt from_unit (get_live_exp v) = cv_word_alloc_get_live_exp (from_wordLang_wordLang_exp v)) ∧
  (get_live_exps_pre v ⇒
   from_sptree_sptree_spt from_unit (get_live_exps v) = cv_get_live_exps (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_word_alloc_get_live_exp_thm (v : wordLang.exp) :
    ∀ (v_1 : List wordLang.exp),
      (word_alloc_get_live_exp_pre v →
          from_sptree_sptree_spt from_unit (get_live_exp v) = cv_word_alloc_get_live_exp (from_wordLang_wordLang_exp v)) ∧
        (get_live_exps_pre v_1 →
          from_sptree_sptree_spt from_unit (get_live_exps v_1) =
            cv_get_live_exps (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4:  [.]
from_pair cv$Num (from_pair cv$Num cv$Num) (get_coalescecost spillcost v) =
  cv_word_alloc_get_coalescecost (from_sptree_sptree_spt f_a spillcost)
    (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)) v) -/
theorem cv_word_alloc_get_coalescecost_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (spillcost : spt α) (v : Nat × Nat × Nat × Nat) :
    from_to f_a t_a →
      from_pair cv.Num (from_pair cv.Num cv.Num) (get_coalescecost spillcost v) =
        cv_word_alloc_get_coalescecost (from_sptree_sptree_spt f_a spillcost)
          (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)) v) := by replayed

/- HOL4: b2c (every_even_colour col) = cv_word_alloc_every_even_colour (from_sptree_sptree_spt cv$Num col) -/
theorem cv_word_alloc_every_even_colour_thm (col : spt Nat) :
    b2c (every_even_colour col) = cv_word_alloc_every_even_colour (from_sptree_sptree_spt cv.Num col) := by replayed

/- HOL4: from_list cv$Num (even_list arg) = cv_word_alloc_even_list (cv$Num arg) -/
theorem cv_word_alloc_even_list_thm (arg : Nat) :
    from_list cv.Num (even_list arg) = cv_word_alloc_even_list (cv.Num arg) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) (canonize_moves ls) =
  cv_word_alloc_canonize_moves (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) ls) -/
theorem cv_word_alloc_canonize_moves_thm (ls : List (Nat × Nat × Nat)) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) (canonize_moves ls) =
      cv_word_alloc_canonize_moves (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) ls) := by replayed

/- HOL4:  [.]
from_list (from_pair cv$Num (from_pair cv$Num f_a)) (canonize_moves_aux curp curm ctr v acc) =
  cv_word_alloc_canonize_moves_aux (cv$Num curp) (f_a curm) (cv$Num ctr) (from_list (from_pair cv$Num f_a) v)
    (from_list (from_pair cv$Num (from_pair cv$Num f_a)) acc) -/
theorem cv_word_alloc_canonize_moves_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (curp : Nat) (curm : α) (ctr : Nat) (v : List (Nat × α)) (acc : List (Nat × Nat × α)) :
    from_to f_a t_a →
      from_list (from_pair cv.Num (from_pair cv.Num f_a)) (canonize_moves_aux curp curm ctr v acc) =
        cv_word_alloc_canonize_moves_aux (cv.Num curp) (f_a curm) (cv.Num ctr) (from_list (from_pair cv.Num f_a) v)
          (from_list (from_pair cv.Num (from_pair cv.Num f_a)) acc) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (val_approx_enc_aux v) =
  cv_val_approx_enc_aux (from_clos_known_clos_known_val_approx v) ∧
  from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (val_approx_enc_aux_list v) =
  cv_val_approx_enc_aux_list (from_list from_clos_known_clos_known_val_approx v) -/
theorem cv_val_approx_enc_aux_thm (v : val_approx) :
    ∀ (v_1 : List val_approx),
      from_num_tree_enc_dec_num_tree_enc_dec_num_tree (val_approx_enc_aux v) =
          cv_val_approx_enc_aux (from_clos_known_clos_known_val_approx v) ∧
        from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (val_approx_enc_aux_list v_1) =
          cv_val_approx_enc_aux_list (from_list from_clos_known_clos_known_val_approx v_1) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num_ x_v) =
  cv_sum_enc_list_enc_prod_enc_num_ (from_sum (from_list (from_pair cv$Num cv$Num)) (from_sptree_sptree_spt cv$Num) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__thm (x_v : List (Nat × Nat) ⊕ spt Nat) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num_ x_v) =
      cv_sum_enc_list_enc_prod_enc_num_
        (from_sum (from_list (from_pair cv.Num cv.Num)) (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__8 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__8
    (from_sum (from_list (from_pair cv$Num from_clos_known_clos_known_val_approx))
       (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__8_thm (x_v : List (Nat × val_approx) ⊕ spt val_approx) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__8 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__8
        (from_sum (from_list (from_pair cv.Num from_clos_known_clos_known_val_approx))
          (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__7 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__7
    (from_sum (from_list (from_pair cv$Num from_unit)) (from_sptree_sptree_spt from_unit) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__7_thm (x_v : List (Nat × Unit) ⊕ spt Unit) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__7 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__7
        (from_sum (from_list (from_pair cv.Num from_unit)) (from_sptree_sptree_spt from_unit) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__6 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__6
    (from_sum (from_list (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp)))
       (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp)) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__6_thm (x_v : List (Nat × Nat × bvl.exp) ⊕ spt (Nat × bvl.exp)) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__6 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__6
        (from_sum (from_list (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp)))
          (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__5 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__5
    (from_sum (from_list (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp)))
       (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp)) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__5_thm (x_v : List (Nat × Nat × bvi.exp) ⊕ spt (Nat × bvi.exp)) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__5 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__5
        (from_sum (from_list (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp)))
          (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__4 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__4
    (from_sum (from_list (from_pair cv$Num from_source_to_flat_source_to_flat_environment))
       (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__4_thm (x_v : List (Nat × environment) ⊕ spt environment) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__4 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__4
        (from_sum (from_list (from_pair cv.Num from_source_to_flat_source_to_flat_environment))
          (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__3 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__3
    (from_sum (from_list (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)))
       (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__3_thm (x_v : List (Nat × spt environment) ⊕ spt (spt environment)) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__3 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__3
        (from_sum (from_list (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)))
          (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (sum_enc_list_enc_prod_enc_num__2 x_v) =
  cv_sum_enc_list_enc_prod_enc_num__2
    (from_sum (from_list (from_pair cv$Num (from_sptree_sptree_spt cv$Num)))
       (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num)) x_v) -/
theorem cv_sum_enc_list_enc_prod_enc_num__2_thm (x_v : List (Nat × spt Nat) ⊕ spt (spt Nat)) :
    from_misc_misc_app_list cv.Num (sum_enc_list_enc_prod_enc_num__2 x_v) =
      cv_sum_enc_list_enc_prod_enc_num__2
        (from_sum (from_list (from_pair cv.Num (from_sptree_sptree_spt cv.Num)))
          (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num)) x_v) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num v.reg_names =
  cv_stack_to_lab_recordtype.config.seldef.reg_names (from_stack_to_lab_stack_to_lab_config v) -/
theorem cv_stack_to_lab_recordtype_config_seldef_reg_names_thm (v : stack_to_lab.config) :
    from_sptree_sptree_spt cv.Num (stack_to_lab.recordtype.config.seldef.reg_names v) =
      cv_stack_to_lab_recordtype.config.seldef.reg_names (from_stack_to_lab_stack_to_lab_config v) := by replayed

/- HOL4: b2c v.perf_calls = cv_stack_to_lab_recordtype.config.seldef.perf_calls (from_stack_to_lab_stack_to_lab_config v) -/
theorem cv_stack_to_lab_recordtype_config_seldef_perf_calls_thm (v : stack_to_lab.config) :
    b2c (stack_to_lab.recordtype.config.seldef.perf_calls v) =
      cv_stack_to_lab_recordtype.config.seldef.perf_calls (from_stack_to_lab_stack_to_lab_config v) := by replayed

/- HOL4: b2c v.jump = cv_stack_to_lab_recordtype.config.seldef.jump (from_stack_to_lab_stack_to_lab_config v) -/
theorem cv_stack_to_lab_recordtype_config_seldef_jump_thm (v : stack_to_lab.config) :
    b2c (stack_to_lab.recordtype.config.seldef.jump v) =
      cv_stack_to_lab_recordtype.config.seldef.jump (from_stack_to_lab_stack_to_lab_config v) := by replayed

/- HOL4: from_asm_asm_cmp (negate v) = cv_stack_to_lab_negate (from_asm_asm_cmp v) -/
theorem cv_stack_to_lab_negate_thm (v : cmp) :
    from_asm_asm_cmp (negate v) = cv_stack_to_lab_negate (from_asm_asm_cmp v) := by replayed

/- HOL4: b2c (is_gen_gc v) = cv_stack_to_lab_is_gen_gc (from_data_to_word_data_to_word_gc_kind v) -/
theorem cv_stack_to_lab_is_gen_gc_thm (v : gc_kind) :
    b2c (is_gen_gc v) = cv_stack_to_lab_is_gen_gc (from_data_to_word_data_to_word_gc_kind v) := by replayed

/- HOL4: cv$Num (find_lab n labs) = cv_stack_to_lab_find_lab (cv$Num n) (from_list cv$Num labs) -/
theorem cv_stack_to_lab_find_lab_thm (n : Nat) (labs : List Nat) :
    cv.Num (find_lab n labs) = cv_stack_to_lab_find_lab (cv.Num n) (from_list cv.Num labs) := by replayed

/- HOL4: from_list (from_pair cv$Num from_mlstring_mlstring_mlstring) (stub_names v) = cv_stack_remove_stub_names (from_unit v) -/
theorem cv_stack_remove_stub_names_thm (v : Unit) :
    from_list (from_pair cv.Num from_mlstring_mlstring_mlstring) (stub_names v) = cv_stack_remove_stub_names (from_unit v) := by replayed

/- HOL4: cv$Num (store_pos name) = cv_stack_remove_store_pos (from_stackLang_stackLang_store_name name) -/
theorem cv_stack_remove_store_pos_thm (name : store_name) :
    cv.Num (store_pos name) = cv_stack_remove_store_pos (from_stackLang_stackLang_store_name name) := by replayed

/- HOL4: from_list from_stackLang_stackLang_store_name store_list = cv_stack_remove_store_list (cv$Num 0) -/
theorem cv_stack_remove_store_list_thm :
    from_list from_stackLang_stackLang_store_name store_list = cv_stack_remove_store_list (cv.Num 0) := by replayed

/- HOL4: cv$Num store_length = cv_stack_remove_store_length (cv$Num 0) -/
theorem cv_stack_remove_store_length_thm : cv.Num store_length = cv_stack_remove_store_length (cv.Num 0) := by replayed

/- HOL4: from_sum f_a cv$Num (dest_find_name f v) =
  cv_stack_names_dest_find_name (from_sptree_sptree_spt cv$Num f) (from_sum f_a cv$Num v) -/
theorem cv_stack_names_dest_find_name_thm {α : Type} [Nonempty α] (f_a : α → cv) (f : spt Nat) (v : α ⊕ Nat) :
    from_sum f_a cv.Num (dest_find_name f v) =
      cv_stack_names_dest_find_name (from_sptree_sptree_spt cv.Num f) (from_sum f_a cv.Num v) := by replayed

/- HOL4:  [.] b2c (wf v) = cv_sptree_wf (from_sptree_sptree_spt f_a v) -/
theorem cv_sptree_wf_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v : spt α) :
    from_to f_a t_a → b2c (wf v) = cv_sptree_wf (from_sptree_sptree_spt f_a v) := by replayed

/- HOL4:  [.]
from_sptree_sptree_spt f_a (inter_eq v t) =
  cv_sptree_inter_eq (from_sptree_sptree_spt f_a v) (from_sptree_sptree_spt f_a t) -/
theorem cv_sptree_inter_eq_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v : spt α) (t : spt α) :
    from_to f_a t_a →
      from_sptree_sptree_spt f_a (inter_eq v t) =
        cv_sptree_inter_eq (from_sptree_sptree_spt f_a v) (from_sptree_sptree_spt f_a t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_unit_enc x_v) = cv_spt_enc'_unit_enc (from_sptree_sptree_spt from_unit x_v) -/
theorem cv_spt_enc'_unit_enc_thm (x_v : spt Unit) :
    from_misc_misc_app_list cv.Num (spt_enc'_unit_enc x_v) = cv_spt_enc'_unit_enc (from_sptree_sptree_spt from_unit x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_source_to_flat_enviro x_v) =
  cv_spt_enc'_source_to_flat_enviro (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_v) -/
theorem cv_spt_enc'_source_to_flat_enviro_thm (x_v : spt environment) :
    from_misc_misc_app_list cv.Num (spt_enc'_source_to_flat_enviro x_v) =
      cv_spt_enc'_source_to_flat_enviro (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_prod_enc_num_enc_bvl_ x_v) =
  cv_spt_enc'_prod_enc_num_enc_bvl_ (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) x_v) -/
theorem cv_spt_enc'_prod_enc_num_enc_bvl__thm (x_v : spt (Nat × bvl.exp)) :
    from_misc_misc_app_list cv.Num (spt_enc'_prod_enc_num_enc_bvl_ x_v) =
      cv_spt_enc'_prod_enc_num_enc_bvl_ (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_prod_enc_num_enc_bvi_ x_v) =
  cv_spt_enc'_prod_enc_num_enc_bvi_ (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) x_v) -/
theorem cv_spt_enc'_prod_enc_num_enc_bvi__thm (x_v : spt (Nat × bvi.exp)) :
    from_misc_misc_app_list cv.Num (spt_enc'_prod_enc_num_enc_bvi_ x_v) =
      cv_spt_enc'_prod_enc_num_enc_bvi_ (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_o_sum_enc_list_enc_pr x_v) =
  cv_spt_enc'_o_sum_enc_list_enc_pr (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) x_v) -/
theorem cv_spt_enc'_o_sum_enc_list_enc_pr_thm (x_v : spt (spt Nat)) :
    from_misc_misc_app_list cv.Num (spt_enc'_o_sum_enc_list_enc_pr x_v) =
      cv_spt_enc'_o_sum_enc_list_enc_pr (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_o_sum_enc_list_enc_pr_1 x_v) =
  cv_spt_enc'_o_sum_enc_list_enc_pr_1
    (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem cv_spt_enc'_o_sum_enc_list_enc_pr_1_thm (x_v : spt (spt environment)) :
    from_misc_misc_app_list cv.Num (spt_enc'_o_sum_enc_list_enc_pr_1 x_v) =
      cv_spt_enc'_o_sum_enc_list_enc_pr_1
        (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_num_enc x_v) = cv_spt_enc'_num_enc (from_sptree_sptree_spt cv$Num x_v) -/
theorem cv_spt_enc'_num_enc_thm (x_v : spt Nat) :
    from_misc_misc_app_list cv.Num (spt_enc'_num_enc x_v) = cv_spt_enc'_num_enc (from_sptree_sptree_spt cv.Num x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc'_clos_known_val_approx x_v) =
  cv_spt_enc'_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_v) -/
theorem cv_spt_enc'_clos_known_val_approx_thm (x_v : spt val_approx) :
    from_misc_misc_app_list cv.Num (spt_enc'_clos_known_val_approx x_v) =
      cv_spt_enc'_clos_known_val_approx (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_unit_enc x_t) = cv_spt_enc''_unit_enc (from_sptree_sptree_spt from_unit x_t) -/
theorem cv_spt_enc''_unit_enc_thm (x_t : spt Unit) :
    from_misc_misc_app_list cv.Num (spt_enc''_unit_enc x_t) = cv_spt_enc''_unit_enc (from_sptree_sptree_spt from_unit x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_source_to_flat_envir x_t) =
  cv_spt_enc''_source_to_flat_envir (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_t) -/
theorem cv_spt_enc''_source_to_flat_envir_thm (x_t : spt environment) :
    from_misc_misc_app_list cv.Num (spt_enc''_source_to_flat_envir x_t) =
      cv_spt_enc''_source_to_flat_envir (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_prod_enc_num_enc_bvl x_t) =
  cv_spt_enc''_prod_enc_num_enc_bvl (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) x_t) -/
theorem cv_spt_enc''_prod_enc_num_enc_bvl_thm (x_t : spt (Nat × bvl.exp)) :
    from_misc_misc_app_list cv.Num (spt_enc''_prod_enc_num_enc_bvl x_t) =
      cv_spt_enc''_prod_enc_num_enc_bvl (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_prod_enc_num_enc_bvi x_t) =
  cv_spt_enc''_prod_enc_num_enc_bvi (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) x_t) -/
theorem cv_spt_enc''_prod_enc_num_enc_bvi_thm (x_t : spt (Nat × bvi.exp)) :
    from_misc_misc_app_list cv.Num (spt_enc''_prod_enc_num_enc_bvi x_t) =
      cv_spt_enc''_prod_enc_num_enc_bvi (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_o_sum_enc_list_enc_p x_t) =
  cv_spt_enc''_o_sum_enc_list_enc_p (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) x_t) -/
theorem cv_spt_enc''_o_sum_enc_list_enc_p_thm (x_t : spt (spt Nat)) :
    from_misc_misc_app_list cv.Num (spt_enc''_o_sum_enc_list_enc_p x_t) =
      cv_spt_enc''_o_sum_enc_list_enc_p (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_o_sum_enc_list_enc_p_2 x_t) =
  cv_spt_enc''_o_sum_enc_list_enc_p_2
    (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_t) -/
theorem cv_spt_enc''_o_sum_enc_list_enc_p_2_thm (x_t : spt (spt environment)) :
    from_misc_misc_app_list cv.Num (spt_enc''_o_sum_enc_list_enc_p_2 x_t) =
      cv_spt_enc''_o_sum_enc_list_enc_p_2
        (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_num_enc x_t) = cv_spt_enc''_num_enc (from_sptree_sptree_spt cv$Num x_t) -/
theorem cv_spt_enc''_num_enc_thm (x_t : spt Nat) :
    from_misc_misc_app_list cv.Num (spt_enc''_num_enc x_t) = cv_spt_enc''_num_enc (from_sptree_sptree_spt cv.Num x_t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (spt_enc''_clos_known_val_appro x_t) =
  cv_spt_enc''_clos_known_val_appro (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_t) -/
theorem cv_spt_enc''_clos_known_val_appro_thm (x_t : spt val_approx) :
    from_misc_misc_app_list cv.Num (spt_enc''_clos_known_val_appro x_t) =
      cv_spt_enc''_clos_known_val_appro (from_sptree_sptree_spt from_clos_known_clos_known_val_approx x_t) := by replayed

/- HOL4:  [.]
from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_list (from_pair (from_option f_a) (from_option f_a))))
    (split_at_pki_lam_lam___SND_lam x_acc x_i x_v y_v1 y_v2 y_v0 y_v3 y_v4) =
  cv_split_at_pki_lam_lam___SND_lam (from_list (from_pair (from_option f_a) (from_option f_a)) x_acc) (cv$Num x_i)
    (from_list (from_pair (from_option f_a) (from_option f_a)) x_v)
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1) (from_option f_a y_v2)
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v0)
    (from_list (from_pair (from_option f_a) (from_option f_a)) y_v3) (from_option f_a y_v4) -/
theorem cv_split_at_pki_lam_lam___SND_lam_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (x_acc : List (Option α × Option α)) (x_i : Nat) (x_v : List (Option α × Option α)) (y_v1 : List (Option α × Option α)) (y_v2 : Option α) (y_v0 : List (Option α × Option α)) (y_v3 : List (Option α × Option α)) (y_v4 : Option α) :
    from_to f_a t_a →
      from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
          (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_list (from_pair (from_option f_a) (from_option f_a))))
          (split_at_pki_lam_lam___SND_lam x_acc x_i x_v y_v1 y_v2 y_v0 y_v3 y_v4) =
        cv_split_at_pki_lam_lam___SND_lam (from_list (from_pair (from_option f_a) (from_option f_a)) x_acc) (cv.Num x_i)
          (from_list (from_pair (from_option f_a) (from_option f_a)) x_v)
          (from_list (from_pair (from_option f_a) (from_option f_a)) y_v1) (from_option f_a y_v2)
          (from_list (from_pair (from_option f_a) (from_option f_a)) y_v0)
          (from_list (from_pair (from_option f_a) (from_option f_a)) y_v3) (from_option f_a y_v4) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (sort_canonize ls) =
  cv_sort_canonize (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) ls) -/
theorem cv_sort_canonize_thm (ls : List (Nat × Nat × Nat)) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (sort_canonize ls) =
      cv_sort_canonize (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) ls) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (sort3_tail_lam_lam_pair_CASE_l x_z x_y x_x x_neg) =
  cv_sort3_tail_lam_lam_pair_CASE_l (from_pair cv$Num (from_pair cv$Num cv$Num) x_z)
    (from_pair cv$Num (from_pair cv$Num cv$Num) x_y) (from_pair cv$Num (from_pair cv$Num cv$Num) x_x) (b2c x_neg) -/
theorem cv_sort3_tail_lam_lam_pair_CASE_l_thm (x_z : Nat × Nat × Nat) (x_y : Nat × Nat × Nat) (x_x : Nat × Nat × Nat) (x_neg : Prop) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (sort3_tail_lam_lam_pair_CASE_l x_z x_y x_x x_neg) =
      cv_sort3_tail_lam_lam_pair_CASE_l (from_pair cv.Num (from_pair cv.Num cv.Num) x_z)
        (from_pair cv.Num (from_pair cv.Num cv.Num) x_y) (from_pair cv.Num (from_pair cv.Num cv.Num) x_x) (b2c x_neg) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (sort2_tail_lam_lam_pair_CASE_l x_y x_x x_neg) =
  cv_sort2_tail_lam_lam_pair_CASE_l (from_pair cv$Num (from_pair cv$Num cv$Num) x_y)
    (from_pair cv$Num (from_pair cv$Num cv$Num) x_x) (b2c x_neg) -/
theorem cv_sort2_tail_lam_lam_pair_CASE_l_thm (x_y : Nat × Nat × Nat) (x_x : Nat × Nat × Nat) (x_neg : Prop) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (sort2_tail_lam_lam_pair_CASE_l x_y x_x x_neg) =
      cv_sort2_tail_lam_lam_pair_CASE_l (from_pair cv.Num (from_pair cv.Num cv.Num) x_y)
        (from_pair cv.Num (from_pair cv.Num cv.Num) x_x) (b2c x_neg) := by replayed

/- HOL4: b2c (do_con_check cenv n_opt l) =
  cv_semanticPrimitives_do_con_check
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp) cenv)
    (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) n_opt)
    (cv$Num l) -/
theorem cv_semanticPrimitives_do_con_check_thm (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (n_opt : Option («namespace».id mlstring mlstring)) (l : Nat) :
    b2c (do_con_check cenv n_opt l) =
      cv_semanticPrimitives_do_con_check
        (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
          (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp) cenv)
        (from_option (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring) n_opt)
        (cv.Num l) := by replayed

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
    (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp) (build_tdefs next_stamp v) =
  cv_semanticPrimitives_build_tdefs (cv$Num next_stamp)
    (from_list
       (from_pair (from_list from_mlstring_mlstring_mlstring)
          (from_pair from_mlstring_mlstring_mlstring
             (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t))))) v) -/
theorem cv_semanticPrimitives_build_tdefs_thm (next_stamp : Nat) (v : List (List mlstring × mlstring × List (mlstring × List ast_t))) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp) (build_tdefs next_stamp v) =
      cv_semanticPrimitives_build_tdefs (cv.Num next_stamp)
        (from_list
          (from_pair (from_list from_mlstring_mlstring_mlstring)
            (from_pair from_mlstring_mlstring_mlstring
              (from_list (from_pair from_mlstring_mlstring_mlstring (from_list from_ast_ast_ast_t)))))
          v) := by replayed

/- HOL4: from_list
    (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num from_semanticPrimitives_semanticPrimitives_stamp))
    (build_constrs stamp condefs) =
  cv_semanticPrimitives_build_constrs (cv$Num stamp)
    (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) condefs) -/
theorem cv_semanticPrimitives_build_constrs_thm {α : Type} [Nonempty α] (stamp : Nat) (condefs : List (mlstring × List α)) (f_a : α → cv) :
    from_list
        (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num from_semanticPrimitives_semanticPrimitives_stamp))
        (build_constrs stamp condefs) =
      cv_semanticPrimitives_build_constrs (cv.Num stamp)
        (from_list (from_pair from_mlstring_mlstring_mlstring (from_list f_a)) condefs) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (numset_list_delete v t) =
  cv_reg_alloc_numset_list_delete (from_list cv$Num v) (from_sptree_sptree_spt f_a t) -/
theorem cv_reg_alloc_numset_list_delete_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List Nat) (t : spt α) :
    from_sptree_sptree_spt f_a (numset_list_delete v t) =
      cv_reg_alloc_numset_list_delete (from_list cv.Num v) (from_sptree_sptree_spt f_a t) := by replayed

/- HOL4: b2c (is_phy_var n) = cv_reg_alloc_is_phy_var (cv$Num n) -/
theorem cv_reg_alloc_is_phy_var_thm (n : Nat) : b2c (is_phy_var n) = cv_reg_alloc_is_phy_var (cv.Num n) := by replayed

/- HOL4: b2c (is_alloc_var n) = cv_reg_alloc_is_alloc_var (cv$Num n) -/
theorem cv_reg_alloc_is_alloc_var_thm (n : Nat) :
    b2c (is_alloc_var n) = cv_reg_alloc_is_alloc_var (cv.Num n) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_o_sum_enc_list_enc_pr x_v) =
  cv_prod_enc_o_sum_enc_list_enc_pr
    (from_pair (from_sptree_sptree_spt from_unit)
       (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) x_v) -/
theorem cv_prod_enc_o_sum_enc_list_enc_pr_thm (x_v : spt Unit × List (Nat × Nat × closLang.exp)) :
    from_misc_misc_app_list cv.Num (prod_enc_o_sum_enc_list_enc_pr x_v) =
      cv_prod_enc_o_sum_enc_list_enc_pr
        (from_pair (from_sptree_sptree_spt from_unit)
          (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_unit_enc x_v) =
  cv_prod_enc_num_enc_unit_enc (from_pair cv$Num from_unit x_v) -/
theorem cv_prod_enc_num_enc_unit_enc_thm (x_v : Nat × Unit) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_unit_enc x_v) =
      cv_prod_enc_num_enc_unit_enc (from_pair cv.Num from_unit x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_unit x_v) =
  cv_prod_enc_num_enc_spt_enc'_unit (from_pair cv$Num (from_sptree_sptree_spt from_unit) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_unit_thm (x_v : Nat × spt Unit) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_unit x_v) =
      cv_prod_enc_num_enc_spt_enc'_unit (from_pair cv.Num (from_sptree_sptree_spt from_unit) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_sour x_v) =
  cv_prod_enc_num_enc_spt_enc'_sour
    (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_sour_thm (x_v : Nat × spt environment) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_sour x_v) =
      cv_prod_enc_num_enc_spt_enc'_sour
        (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_prod x_v) =
  cv_prod_enc_num_enc_spt_enc'_prod (from_pair cv$Num (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp)) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_prod_thm (x_v : Nat × spt (Nat × bvi.exp)) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_prod x_v) =
      cv_prod_enc_num_enc_spt_enc'_prod
        (from_pair cv.Num (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_prod_2 x_v) =
  cv_prod_enc_num_enc_spt_enc'_prod_2
    (from_pair cv$Num (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp)) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_prod_2_thm (x_v : Nat × spt (Nat × bvl.exp)) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_prod_2 x_v) =
      cv_prod_enc_num_enc_spt_enc'_prod_2
        (from_pair cv.Num (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_o_su x_v) =
  cv_prod_enc_num_enc_spt_enc'_o_su (from_pair cv$Num (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num)) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_o_su_thm (x_v : Nat × spt (spt Nat)) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_o_su x_v) =
      cv_prod_enc_num_enc_spt_enc'_o_su (from_pair cv.Num (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_o_su_2 x_v) =
  cv_prod_enc_num_enc_spt_enc'_o_su_2
    (from_pair cv$Num (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment))
       x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_o_su_2_thm (x_v : Nat × spt (spt environment)) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_o_su_2 x_v) =
      cv_prod_enc_num_enc_spt_enc'_o_su_2
        (from_pair cv.Num (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment))
          x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_num_ x_v) =
  cv_prod_enc_num_enc_spt_enc'_num_ (from_pair cv$Num (from_sptree_sptree_spt cv$Num) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_num__thm (x_v : Nat × spt Nat) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_num_ x_v) =
      cv_prod_enc_num_enc_spt_enc'_num_ (from_pair cv.Num (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_spt_enc'_clos x_v) =
  cv_prod_enc_num_enc_spt_enc'_clos
    (from_pair cv$Num (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) -/
theorem cv_prod_enc_num_enc_spt_enc'_clos_thm (x_v : Nat × spt val_approx) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_spt_enc'_clos x_v) =
      cv_prod_enc_num_enc_spt_enc'_clos
        (from_pair cv.Num (from_sptree_sptree_spt from_clos_known_clos_known_val_approx) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_source_to_fla x_v) =
  cv_prod_enc_num_enc_source_to_fla (from_pair cv$Num from_source_to_flat_source_to_flat_environment x_v) -/
theorem cv_prod_enc_num_enc_source_to_fla_thm (x_v : Nat × environment) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_source_to_fla x_v) =
      cv_prod_enc_num_enc_source_to_fla (from_pair cv.Num from_source_to_flat_source_to_flat_environment x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_prod_enc_num_ x_v) =
  cv_prod_enc_num_enc_prod_enc_num_ (from_pair cv$Num (from_pair cv$Num from_bvi_bvi_exp) x_v) -/
theorem cv_prod_enc_num_enc_prod_enc_num__thm (x_v : Nat × Nat × bvi.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_prod_enc_num_ x_v) =
      cv_prod_enc_num_enc_prod_enc_num_ (from_pair cv.Num (from_pair cv.Num from_bvi_bvi_exp) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_prod_enc_num__3 x_v) =
  cv_prod_enc_num_enc_prod_enc_num__3 (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp) x_v) -/
theorem cv_prod_enc_num_enc_prod_enc_num__3_thm (x_v : Nat × Nat × closLang.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_prod_enc_num__3 x_v) =
      cv_prod_enc_num_enc_prod_enc_num__3 (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_prod_enc_num__2 x_v) =
  cv_prod_enc_num_enc_prod_enc_num__2 (from_pair cv$Num (from_pair cv$Num from_bvl_bvl_exp) x_v) -/
theorem cv_prod_enc_num_enc_prod_enc_num__2_thm (x_v : Nat × Nat × bvl.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_prod_enc_num__2 x_v) =
      cv_prod_enc_num_enc_prod_enc_num__2 (from_pair cv.Num (from_pair cv.Num from_bvl_bvl_exp) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_option_enc_pr x_v) =
  cv_prod_enc_num_enc_option_enc_pr
    (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)))) x_v) -/
theorem cv_prod_enc_num_enc_option_enc_pr_thm (x_v : Nat × Option (Nat × List (Nat × Nat))) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_option_enc_pr x_v) =
      cv_prod_enc_num_enc_option_enc_pr
        (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_o_sum_enc_lis x_v) =
  cv_prod_enc_num_enc_o_sum_enc_lis (from_pair cv$Num (from_sptree_sptree_spt cv$Num) x_v) -/
theorem cv_prod_enc_num_enc_o_sum_enc_lis_thm (x_v : Nat × spt Nat) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_o_sum_enc_lis x_v) =
      cv_prod_enc_num_enc_o_sum_enc_lis (from_pair cv.Num (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_o_sum_enc_lis_2 x_v) =
  cv_prod_enc_num_enc_o_sum_enc_lis_2
    (from_pair cv$Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) -/
theorem cv_prod_enc_num_enc_o_sum_enc_lis_2_thm (x_v : Nat × spt environment) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_o_sum_enc_lis_2 x_v) =
      cv_prod_enc_num_enc_o_sum_enc_lis_2
        (from_pair cv.Num (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_num_enc x_v) =
  cv_prod_enc_num_enc_num_enc (from_pair cv$Num cv$Num x_v) -/
theorem cv_prod_enc_num_enc_num_enc_thm (x_v : Nat × Nat) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_num_enc x_v) =
      cv_prod_enc_num_enc_num_enc (from_pair cv.Num cv.Num x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_list_enc_prod x_v) =
  cv_prod_enc_num_enc_list_enc_prod (from_pair cv$Num (from_list (from_pair cv$Num cv$Num)) x_v) -/
theorem cv_prod_enc_num_enc_list_enc_prod_thm (x_v : Nat × List (Nat × Nat)) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_list_enc_prod x_v) =
      cv_prod_enc_num_enc_list_enc_prod (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_closLang_exp_ x_v) =
  cv_prod_enc_num_enc_closLang_exp_ (from_pair cv$Num from_closLang_closLang_exp x_v) -/
theorem cv_prod_enc_num_enc_closLang_exp__thm (x_v : Nat × closLang.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_closLang_exp_ x_v) =
      cv_prod_enc_num_enc_closLang_exp_ (from_pair cv.Num from_closLang_closLang_exp x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_clos_known_va x_v) =
  cv_prod_enc_num_enc_clos_known_va (from_pair cv$Num from_clos_known_clos_known_val_approx x_v) -/
theorem cv_prod_enc_num_enc_clos_known_va_thm (x_v : Nat × val_approx) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_clos_known_va x_v) =
      cv_prod_enc_num_enc_clos_known_va (from_pair cv.Num from_clos_known_clos_known_val_approx x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_bvl_exp_enc x_v) =
  cv_prod_enc_num_enc_bvl_exp_enc (from_pair cv$Num from_bvl_bvl_exp x_v) -/
theorem cv_prod_enc_num_enc_bvl_exp_enc_thm (x_v : Nat × bvl.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_bvl_exp_enc x_v) =
      cv_prod_enc_num_enc_bvl_exp_enc (from_pair cv.Num from_bvl_bvl_exp x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_num_enc_bvi_exp_enc x_v) =
  cv_prod_enc_num_enc_bvi_exp_enc (from_pair cv$Num from_bvi_bvi_exp x_v) -/
theorem cv_prod_enc_num_enc_bvi_exp_enc_thm (x_v : Nat × bvi.exp) :
    from_misc_misc_app_list cv.Num (prod_enc_num_enc_bvi_exp_enc x_v) =
      cv_prod_enc_num_enc_bvi_exp_enc (from_pair cv.Num from_bvi_bvi_exp x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_mlstring_enc_source_t x_v) =
  cv_prod_enc_mlstring_enc_source_t
    (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name x_v) -/
theorem cv_prod_enc_mlstring_enc_source_t_thm (x_v : mlstring × var_name) :
    from_misc_misc_app_list cv.Num (prod_enc_mlstring_enc_source_t x_v) =
      cv_prod_enc_mlstring_enc_source_t
        (from_pair from_mlstring_mlstring_mlstring from_source_to_flat_source_to_flat_var_name x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_mlstring_enc_prod_enc x_v) =
  cv_prod_enc_mlstring_enc_prod_enc (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num) x_v) -/
theorem cv_prod_enc_mlstring_enc_prod_enc_thm (x_v : mlstring × Nat × Nat) :
    from_misc_misc_app_list cv.Num (prod_enc_mlstring_enc_prod_enc x_v) =
      cv_prod_enc_mlstring_enc_prod_enc (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (prod_enc_mlstring_enc_prod_enc_2 x_v) =
  cv_prod_enc_mlstring_enc_prod_enc_2
    (from_pair from_mlstring_mlstring_mlstring
       (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) x_v) -/
theorem cv_prod_enc_mlstring_enc_prod_enc_2_thm (x_v : mlstring × Nat × Option (Nat × List (Nat × Nat))) :
    from_misc_misc_app_list cv.Num (prod_enc_mlstring_enc_prod_enc_2 x_v) =
      cv_prod_enc_mlstring_enc_prod_enc_2
        (from_pair from_mlstring_mlstring_mlstring
          (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) x_v) := by replayed

/- HOL4:  [.]
from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_list (from_pair (from_option f_a) (from_option f_a)))) (pmov s) =
  cv_parmove_pmov
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
          (from_list (from_pair (from_option f_a) (from_option f_a)))) s) -/
theorem cv_parmove_pmov_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (s : List (Option α × Option α) × List (Option α × Option α) × List (Option α × Option α)) :
    from_to f_a t_a →
      from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
          (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_list (from_pair (from_option f_a) (from_option f_a))))
          (pmov s) =
        cv_parmove_pmov
          (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
              (from_list (from_pair (from_option f_a) (from_option f_a))))
            s) := by replayed

/- HOL4:  [.]
from_list (from_pair (from_option f_a) (from_option f_a)) (parmove xs) =
  cv_parmove_parmove (from_list (from_pair f_a f_a) xs) -/
theorem cv_parmove_parmove_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (xs : List (α × α)) :
    from_to f_a t_a →
      from_list (from_pair (from_option f_a) (from_option f_a)) (parmove xs) =
        cv_parmove_parmove (from_list (from_pair f_a f_a) xs) := by replayed

/- HOL4:  [.]
from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_list (from_pair (from_option f_a) (from_option f_a)))) (fstep st) =
  cv_parmove_fstep
    (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
       (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
          (from_list (from_pair (from_option f_a) (from_option f_a)))) st) -/
theorem cv_parmove_fstep_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (st : List (Option α × Option α) × List (Option α × Option α) × List (Option α × Option α)) :
    from_to f_a t_a →
      from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
          (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_list (from_pair (from_option f_a) (from_option f_a))))
          (fstep st) =
        cv_parmove_fstep
          (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
            (from_pair (from_list (from_pair (from_option f_a) (from_option f_a)))
              (from_list (from_pair (from_option f_a) (from_option f_a))))
            st) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (option_enc_prod_enc_num_enc_li x_v) =
  cv_option_enc_prod_enc_num_enc_li (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))) x_v) -/
theorem cv_option_enc_prod_enc_num_enc_li_thm (x_v : Option (Nat × List (Nat × Nat))) :
    from_misc_misc_app_list cv.Num (option_enc_prod_enc_num_enc_li x_v) =
      cv_option_enc_prod_enc_num_enc_li (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (option_enc_o_sum_enc_list_enc_ x_v) =
  cv_option_enc_o_sum_enc_list_enc_ (from_option (from_sptree_sptree_spt cv$Num) x_v) -/
theorem cv_option_enc_o_sum_enc_list_enc__thm (x_v : Option (spt Nat)) :
    from_misc_misc_app_list cv.Num (option_enc_o_sum_enc_list_enc_ x_v) =
      cv_option_enc_o_sum_enc_list_enc_ (from_option (from_sptree_sptree_spt cv.Num) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (option_enc_list_enc_ffi_ffinam x_v) =
  cv_option_enc_list_enc_ffi_ffinam (from_option (from_list from_ffi_ffi_ffiname) x_v) -/
theorem cv_option_enc_list_enc_ffi_ffinam_thm (x_v : Option (List ffiname)) :
    from_misc_misc_app_list cv.Num (option_enc_list_enc_ffi_ffinam x_v) =
      cv_option_enc_list_enc_ffi_ffinam (from_option (from_list from_ffi_ffi_ffiname) x_v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (option_enc_clos_known_config_e x_v) =
  cv_option_enc_clos_known_config_e (from_option from_clos_known_clos_known_config x_v) -/
theorem cv_option_enc_clos_known_config_e_thm (x_v : Option clos_known.config) :
    from_misc_misc_app_list cv.Num (option_enc_clos_known_config_e x_v) =
      cv_option_enc_clos_known_config_e (from_option from_clos_known_clos_known_config x_v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc'_num_enc' x_v) =
  cv_option_enc'_num_enc' (from_option cv$Num x_v) -/
theorem cv_option_enc'_num_enc'_thm (x_v : Option Nat) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc'_num_enc' x_v) =
      cv_option_enc'_num_enc' (from_option cv.Num x_v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc'_list_enc'_num_enc' x_v) =
  cv_option_enc'_list_enc'_num_enc' (from_option (from_list cv$Num) x_v) -/
theorem cv_option_enc'_list_enc'_num_enc'_thm (x_v : Option (List Nat)) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (option_enc'_list_enc'_num_enc' x_v) =
      cv_option_enc'_list_enc'_num_enc' (from_option (from_list cv.Num) x_v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (word64_enc' n) = cv_num_tree_enc_dec_word64_enc' (from_word n) -/
theorem cv_num_tree_enc_dec_word64_enc'_thm (n : word (Fin 64)) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (word64_enc' n) = cv_num_tree_enc_dec_word64_enc' (from_word n) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (num_tree_enc t) =
  cv_num_tree_enc_dec_num_tree_enc (from_num_tree_enc_dec_num_tree_enc_dec_num_tree t) -/
theorem cv_num_tree_enc_dec_num_tree_enc_thm (t : num_tree) :
    from_misc_misc_app_list cv.Num (num_tree_enc t) =
      cv_num_tree_enc_dec_num_tree_enc (from_num_tree_enc_dec_num_tree_enc_dec_num_tree t) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (num_tree_enc' v) =
  cv_num_tree_enc_dec_num_tree_enc' (from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree v) -/
theorem cv_num_tree_enc_dec_num_tree_enc'_thm (v : List num_tree) :
    from_misc_misc_app_list cv.Num (num_tree_enc' v) =
      cv_num_tree_enc_dec_num_tree_enc' (from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree v) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (num_enc' n) = cv_num_tree_enc_dec_num_enc' (cv$Num n) -/
theorem cv_num_tree_enc_dec_num_enc'_thm (n : Nat) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (num_enc' n) = cv_num_tree_enc_dec_num_enc' (cv.Num n) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (int_enc' n) = cv_num_tree_enc_dec_int_enc' (from_int n) -/
theorem cv_num_tree_enc_dec_int_enc'_thm (n : Int) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (int_enc' n) = cv_num_tree_enc_dec_int_enc' (from_int n) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (chr_enc' c) = cv_num_tree_enc_dec_chr_enc' (from_char c) -/
theorem cv_num_tree_enc_dec_chr_enc'_thm (c : char) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (chr_enc' c) = cv_num_tree_enc_dec_chr_enc' (from_char c) := by replayed

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bool_enc' v) = cv_num_tree_enc_dec_bool_enc' (b2c v) -/
theorem cv_num_tree_enc_dec_bool_enc'_thm (v : Prop) :
    from_num_tree_enc_dec_num_tree_enc_dec_num_tree (bool_enc' v) = cv_num_tree_enc_dec_bool_enc' (b2c v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (word_enc arg) = cv_num_list_enc_dec_word_enc (from_word arg) -/
theorem cv_num_list_enc_dec_word_enc_thm (arg : word (Fin 8)) :
    from_misc_misc_app_list cv.Num (word_enc arg) = cv_num_list_enc_dec_word_enc (from_word arg) := by replayed

/- HOL4: from_misc_misc_app_list f_a (unit_enc n) = cv_num_list_enc_dec_unit_enc (from_unit n) -/
theorem cv_num_list_enc_dec_unit_enc_thm {α : Type} [Nonempty α] (f_a : α → cv) (n : Unit) :
    from_misc_misc_app_list f_a (unit_enc n) = cv_num_list_enc_dec_unit_enc (from_unit n) := by replayed

/- HOL4: cv$Num (spt_depth v) = cv_num_list_enc_dec_spt_depth (from_sptree_sptree_spt f_a v) -/
theorem cv_num_list_enc_dec_spt_depth_thm {α : Type} [Nonempty α] (v : spt α) (f_a : α → cv) :
    cv.Num (spt_depth v) = cv_num_list_enc_dec_spt_depth (from_sptree_sptree_spt f_a v) := by replayed

/- HOL4: from_list from_char (rev_nums_to_chars v res) =
  cv_num_list_enc_dec_rev_nums_to_chars (from_list cv$Num v) (from_list from_char res) -/
theorem cv_num_list_enc_dec_rev_nums_to_chars_thm (v : List Nat) (res : List char) :
    from_list from_char (rev_nums_to_chars v res) =
      cv_num_list_enc_dec_rev_nums_to_chars (from_list cv.Num v) (from_list from_char res) := by replayed

/- HOL4: num_list_enc_dec_num_to_chars_pre n ⇒
  from_list from_char (num_to_chars n) = cv_num_list_enc_dec_num_to_chars (cv$Num n) -/
theorem cv_num_list_enc_dec_num_to_chars_thm (n : Nat) :
    num_list_enc_dec_num_to_chars_pre n →
      from_list from_char (num_to_chars n) = cv_num_list_enc_dec_num_to_chars (cv.Num n) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (num_enc n) = cv_num_list_enc_dec_num_enc (cv$Num n) -/
theorem cv_num_list_enc_dec_num_enc_thm (n : Nat) :
    from_misc_misc_app_list cv.Num (num_enc n) = cv_num_list_enc_dec_num_enc (cv.Num n) := by replayed

/- HOL4: cv$Num (namespace_depth v) = cv_num_list_enc_dec_namespace_depth (from_namespace_namespace_namespace f_a f_b f_c v) ∧
  cv$Num (namespace_depth_list v) =
  cv_num_list_enc_dec_namespace_depth_list
    (from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b f_c)) v) -/
theorem cv_num_list_enc_dec_namespace_depth_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (v : «namespace».namespace α β γ) (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    ∀ (v_1 : List (α × «namespace».namespace α β γ)),
      cv.Num (namespace_depth v) =
          cv_num_list_enc_dec_namespace_depth (from_namespace_namespace_namespace f_a f_b f_c v) ∧
        cv.Num (namespace_depth_list v_1) =
          cv_num_list_enc_dec_namespace_depth_list
            (from_list (from_pair f_a (from_namespace_namespace_namespace f_a f_b f_c)) v_1) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (mlstring_enc v) = cv_num_list_enc_dec_mlstring_enc (from_mlstring_mlstring_mlstring v) -/
theorem cv_num_list_enc_dec_mlstring_enc_thm (v : mlstring) :
    from_misc_misc_app_list cv.Num (mlstring_enc v) = cv_num_list_enc_dec_mlstring_enc (from_mlstring_mlstring_mlstring v) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (int_enc arg) = cv_num_list_enc_dec_int_enc (from_int arg) -/
theorem cv_num_list_enc_dec_int_enc_thm (arg : Int) :
    from_misc_misc_app_list cv.Num (int_enc arg) = cv_num_list_enc_dec_int_enc (from_int arg) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (char_enc arg) = cv_num_list_enc_dec_char_enc (from_char arg) -/
theorem cv_num_list_enc_dec_char_enc_thm (arg : char) :
    from_misc_misc_app_list cv.Num (char_enc arg) = cv_num_list_enc_dec_char_enc (from_char arg) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (bool_enc arg) = cv_num_list_enc_dec_bool_enc (b2c arg) -/
theorem cv_num_list_enc_dec_bool_enc_thm (arg : Prop) :
    from_misc_misc_app_list cv.Num (bool_enc arg) = cv_num_list_enc_dec_bool_enc (b2c arg) := by replayed

/- HOL4: from_list f_a (append_rev v res) = cv_num_list_enc_dec_append_rev (from_misc_misc_app_list f_a v) (from_list f_a res) -/
theorem cv_num_list_enc_dec_append_rev_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : app_list α) (res : List α) :
    from_list f_a (append_rev v res) = cv_num_list_enc_dec_append_rev (from_misc_misc_app_list f_a v) (from_list f_a res) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (namespace_enc'_2 v) =
  cv_namespace_enc'_2
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) v) ∧
  from_misc_misc_app_list cv$Num (namespace_enc'_2_list v) =
  cv_namespace_enc'_2_list
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
             (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))))) v) -/
theorem cv_namespace_enc'_2_thm (v : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat)))) :
    ∀ (v_1 : List (mlstring × «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))))),
      from_misc_misc_app_list cv.Num (namespace_enc'_2 v) =
          cv_namespace_enc'_2
            (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
              (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) v) ∧
        from_misc_misc_app_list cv.Num (namespace_enc'_2_list v_1) =
          cv_namespace_enc'_2_list
            (from_list
              (from_pair from_mlstring_mlstring_mlstring
                (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                  (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num)))))))
              v_1) := by replayed

/- HOL4: from_misc_misc_app_list cv$Num (namespace_enc'_1 v) =
  cv_namespace_enc'_1
    (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
       from_source_to_flat_source_to_flat_var_name v) ∧
  from_misc_misc_app_list cv$Num (namespace_enc'_1_list v) =
  cv_namespace_enc'_1_list
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
             from_source_to_flat_source_to_flat_var_name)) v) -/
theorem cv_namespace_enc'_1_thm (v : «namespace».namespace mlstring mlstring var_name) :
    ∀ (v_1 : List (mlstring × «namespace».namespace mlstring mlstring var_name)),
      from_misc_misc_app_list cv.Num (namespace_enc'_1 v) =
          cv_namespace_enc'_1
            (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
              from_source_to_flat_source_to_flat_var_name v) ∧
        from_misc_misc_app_list cv.Num (namespace_enc'_1_list v_1) =
          cv_namespace_enc'_1_list
            (from_list
              (from_pair from_mlstring_mlstring_mlstring
                (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
                  from_source_to_flat_source_to_flat_var_name))
              v_1) := by replayed

/- HOL4: b2c (prog_syntax_ok prog) = cv_ml_prog_prog_syntax_ok (from_list from_ast_ast_dec prog) -/
theorem cv_ml_prog_prog_syntax_ok_thm (prog : List dec) :
    b2c (prog_syntax_ok prog) = cv_ml_prog_prog_syntax_ok (from_list from_ast_ast_dec prog) := by replayed

/- HOL4: f_a (the v0 v) = cv_misc_the (f_a v0) (from_option f_a v) -/
theorem cv_misc_the_thm {α : Type} [Nonempty α] (f_a : α → cv) (v0 : α) (v : Option α) :
    f_a (the v0 v) = cv_misc_the (f_a v0) (from_option f_a v) := by replayed

/- HOL4:  [.] from_option cv$Num (find_index v0 v v1) = cv_misc_find_index (f_a v0) (from_list f_a v) (cv$Num v1) -/
theorem cv_misc_find_index_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) (v0 : α) (v : List α) (v1 : Nat) :
    from_to f_a t_a → from_option cv.Num (find_index v0 v v1) = cv_misc_find_index (f_a v0) (from_list f_a v) (cv.Num v1) := by replayed

/- HOL4:  [.] from_list (from_pair f_a f_b) (anub v acc) = cv_misc_anub (from_list (from_pair f_a f_b) v) (from_list f_a acc) -/
theorem cv_misc_anub_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (t_a : cv → α) (f_b : β → cv) (v : List (α × β)) (acc : List α) :
    from_to f_a t_a →
      from_list (from_pair f_a f_b) (anub v acc) = cv_misc_anub (from_list (from_pair f_a f_b) v) (from_list f_a acc) := by replayed

/- HOL4: mergesortN_tail_canonize_pre negate v6 l ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (mergesortN_tail_canonize negate v6 l) =
  cv_mergesortN_tail_canonize (b2c negate) (cv$Num v6) (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) l) -/
theorem cv_mergesortN_tail_canonize_thm (negate : Prop) (v6 : Nat) (l : List (Nat × Nat × Nat)) :
    mergesortN_tail_canonize_pre negate v6 l →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (mergesortN_tail_canonize negate v6 l) =
        cv_mergesortN_tail_canonize (b2c negate) (cv.Num v6) (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) l) := by replayed

/- HOL4: merge_tail_canonize_pre negate v0 v acc ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (merge_tail_canonize negate v0 v acc) =
  cv_merge_tail_canonize (b2c negate) (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) v0)
    (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) v)
    (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) acc) -/
theorem cv_merge_tail_canonize_thm (negate : Prop) (v0 : List (Nat × Nat × Nat)) (v : List (Nat × Nat × Nat)) (acc : List (Nat × Nat × Nat)) :
    merge_tail_canonize_pre negate v0 v acc →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (merge_tail_canonize negate v0 v acc) =
        cv_merge_tail_canonize (b2c negate) (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) v0)
          (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) v)
          (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) acc) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (mapi_lam_lam_LET_lam_option_CA x_pt y_t1) =
  cv_mapi_lam_lam_LET_lam_option_CA
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_pt)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) y_t1) -/
theorem cv_mapi_lam_lam_LET_lam_option_CA_thm (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) (y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (mapi_lam_lam_LET_lam_option_CA x_pt y_t1) =
      cv_mapi_lam_lam_LET_lam_option_CA
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_pt)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) y_t1) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (mapi0_lam_lam_LET_lam_option_C x_v x_i y_y_t1) =
  cv_mapi0_lam_lam_LET_lam_option_C
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_v)
    (cv$Num x_i)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) y_y_t1) -/
theorem cv_mapi0_lam_lam_LET_lam_option_C_thm (x_v : spt (Nat × Nat × Nat × Nat × Nat)) (x_i : Nat) (y_y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (mapi0_lam_lam_LET_lam_option_C x_v x_i y_y_t1) =
      cv_mapi0_lam_lam_LET_lam_option_C
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_v)
        (cv.Num x_i)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) y_y_t1) := by replayed

/- HOL4: from_list cv$Num (MAP_total_colour x_v y_colour) =
  cv_MAP_total_colour (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem cv_MAP_total_colour_thm (x_v : List Nat) (y_colour : spt Nat) :
    from_list cv.Num (MAP_total_colour x_v y_colour) =
      cv_MAP_total_colour (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: from_list cv$Num (MAP_o_total_colour_FST_toAList x_v y_colour) =
  cv_MAP_o_total_colour_FST_toAList (from_list (from_pair cv$Num f_a) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem cv_MAP_o_total_colour_FST_toAList_thm {α : Type} [Nonempty α] (x_v : List (Nat × α)) (y_colour : spt Nat) (f_a : α → cv) :
    from_list cv.Num (MAP_o_total_colour_FST_toAList x_v y_colour) =
      cv_MAP_o_total_colour_FST_toAList (from_list (from_pair cv.Num f_a) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_num_enc' x_v) = cv_MAP_num_enc' (from_list cv$Num x_v) -/
theorem cv_MAP_num_enc'_thm (x_v : List Nat) :
    from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_num_enc' x_v) = cv_MAP_num_enc' (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_mlstring_enc' x_v) =
  cv_MAP_mlstring_enc' (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_mlstring_enc'_thm (x_v : List mlstring) :
    from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_mlstring_enc' x_v) =
      cv_MAP_mlstring_enc' (from_list from_mlstring_mlstring_mlstring x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_lookup_eq x_v y_cs) =
  cv_MAP_lookup_eq (from_list cv$Num x_v) (from_word_copy_word_copy_copy_state y_cs) -/
theorem cv_MAP_lookup_eq_thm (x_v : List Nat) (y_cs : copy_state) :
    from_list cv.Num (MAP_lookup_eq x_v y_cs) =
      cv_MAP_lookup_eq (from_list cv.Num x_v) (from_word_copy_word_copy_copy_state y_cs) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (MAP_lam_pair_CASE_lam_lam_pair x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair' (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair'_thm (x_v : List (Nat × Nat × Nat)) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (MAP_lam_pair_CASE_lam_lam_pair x_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair' (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (MAP_lam_pair_CASE_lam_lam_LET_ x_v y_l1) =
  cv_MAP_lam_pair_CASE_lam_lam_LET_ (from_list (from_pair cv$Num cv$Num) x_v) (from_list (from_pair cv$Num cv$Num) y_l1) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_LET__thm (x_v : List (Nat × Nat)) (y_l1 : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (MAP_lam_pair_CASE_lam_lam_LET_ x_v y_l1) =
      cv_MAP_lam_pair_CASE_lam_lam_LET_ (from_list (from_pair cv.Num cv.Num) x_v)
        (from_list (from_pair cv.Num cv.Num) y_l1) := by replayed

/- HOL4: from_list (from_pair cv$Num f_a) (MAP_lam_pair_CASE_lam_lam___to x_v y_colour) =
  cv_MAP_lam_pair_CASE_lam_lam___to (from_list (from_pair cv$Num f_a) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___to_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × α)) (y_colour : spt Nat) :
    from_list (from_pair cv.Num f_a) (MAP_lam_pair_CASE_lam_lam___to x_v y_colour) =
      cv_MAP_lam_pair_CASE_lam_lam___to (from_list (from_pair cv.Num f_a) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (MAP_lam_pair_CASE_lam_lam__ x_v) =
  cv_MAP_lam_pair_CASE_lam_lam__ (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___thm (x_v : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (MAP_lam_pair_CASE_lam_lam__ x_v) =
      cv_MAP_lam_pair_CASE_lam_lam__ (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_list (from_pair (from_option f_a) (from_option f_a)) (MAP_lam_pair_CASE_lam_lam___SO x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___SO (from_list (from_pair f_a f_a) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___SO_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (α × α)) :
    from_list (from_pair (from_option f_a) (from_option f_a)) (MAP_lam_pair_CASE_lam_lam___SO x_v) =
      cv_MAP_lam_pair_CASE_lam_lam___SO (from_list (from_pair f_a f_a) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (MAP_lam_pair_CASE_lam_lam___ca x_v y_v) =
  cv_MAP_lam_pair_CASE_lam_lam___ca (from_list (from_pair cv$Num cv$Num) x_v) (from_word_cse_word_cse_knowledge y_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___ca_thm (x_v : List (Nat × Nat)) (y_v : knowledge) :
    from_list (from_pair cv.Num cv.Num) (MAP_lam_pair_CASE_lam_lam___ca x_v y_v) =
      cv_MAP_lam_pair_CASE_lam_lam___ca (from_list (from_pair cv.Num cv.Num) x_v) (from_word_cse_word_cse_knowledge y_v) := by replayed

/- HOL4: from_list (from_pair cv$Num from_unit) (MAP_lam_pair_CASE_lam_lam___ad x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___ad (from_list (from_pair cv$Num from_unit) x_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___ad_thm (x_v : List (Nat × Unit)) :
    from_list (from_pair cv.Num from_unit) (MAP_lam_pair_CASE_lam_lam___ad x_v) =
      cv_MAP_lam_pair_CASE_lam_lam___ad (from_list (from_pair cv.Num from_unit) x_v) := by replayed

/- HOL4: from_list from_mlstring_mlstring_mlstring (MAP_lam_implode_APPEND_CONS_CH x_v) =
  cv_MAP_lam_implode_APPEND_CONS_CH (from_list (from_list from_char) x_v) -/
theorem cv_MAP_lam_implode_APPEND_CONS_CH_thm (x_v : List (List char)) :
    from_list from_mlstring_mlstring_mlstring (MAP_lam_implode_APPEND_CONS_CH x_v) =
      cv_MAP_lam_implode_APPEND_CONS_CH (from_list (from_list from_char) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num from_unit) (MAP_lam___one x_v) = cv_MAP_lam___one (from_list cv$Num x_v) -/
theorem cv_MAP_lam___one_thm (x_v : List Nat) :
    from_list (from_pair cv.Num from_unit) (MAP_lam___one x_v) = cv_MAP_lam___one (from_list cv.Num x_v) := by replayed

/- HOL4: from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_closLang_const_part_enc' x_v) =
  cv_MAP_closLang_const_part_enc' (from_list from_closLang_closLang_const_part x_v) -/
theorem cv_MAP_closLang_const_part_enc'_thm (x_v : List const_part) :
    from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_closLang_const_part_enc' x_v) =
      cv_MAP_closLang_const_part_enc' (from_list from_closLang_closLang_const_part x_v) := by replayed

/- HOL4: from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_chr_enc' x_v) =
  cv_MAP_chr_enc' (from_list from_char x_v) -/
theorem cv_MAP_chr_enc'_thm (x_v : List char) :
    from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree (MAP_chr_enc' x_v) =
      cv_MAP_chr_enc' (from_list from_char x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_canonicalRegs x_v y_data) =
  cv_MAP_canonicalRegs (from_list cv$Num x_v) (from_word_cse_word_cse_knowledge y_data) -/
theorem cv_MAP_canonicalRegs_thm (x_v : List Nat) (y_data : knowledge) :
    from_list cv.Num (MAP_canonicalRegs x_v y_data) =
      cv_MAP_canonicalRegs (from_list cv.Num x_v) (from_word_cse_word_cse_knowledge y_data) := by replayed

/- HOL4: lookup_listCmp_pre k v ⇒
  from_option f_a (lookup_listCmp k v) =
  cv_lookup_listCmp (from_list cv$Num k) (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) f_a v) -/
theorem cv_lookup_listCmp_thm {α : Type} [Nonempty α] (k : List Nat) (v : balanced_map (List Nat) α) (f_a : α → cv) :
    lookup_listCmp_pre k v →
      from_option f_a (lookup_listCmp k v) =
        cv_lookup_listCmp (from_list cv.Num k) (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) f_a v) := by replayed

end backend_cv
