import CakeML.CvTranslator.Generated.BackendWordCv2
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace backend_word_cv
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop FP FPEqual FPLess FPLessEqual FPMovToReg IMul Imm Load Load32 Load8 Mem Reg Shift SubOverflow addr arch_width arith binop fp inst memop reg_imm)
open ast (shift)
open backend_common (metadata)
open backend_cv (cv_MAP_o_total_colour_FST_toAList cv_MAP_total_colour cv_adjust_vars cv_apply_nummap_key' cv_apply_nummaps_key' cv_arithmetic_DIV2 cv_asm_arch_bytes cv_asm_arch_shift cv_asm_arch_width_bits cv_asm_int_offset_ok cv_check_clash_tree' cv_data_to_word_adjust_sets cv_data_to_word_adjust_var cv_data_to_word_fp_bop_inst cv_data_to_word_fp_cmp_inst cv_data_to_word_fp_top_inst cv_data_to_word_fp_uop_inst cv_data_to_word_get_gen_size cv_data_to_word_get_names cv_data_to_word_lookup_word_op cv_data_to_word_shift_length cv_data_to_word_small_shift_length cv_every_name' cv_genlist_0_lam___2 cv_parmove_parmove cv_sptree_inter_eq cv_stack_names_dest_find_name cv_stack_remove_store_pos cv_stack_to_lab_find_lab cv_stack_to_lab_is_gen_gc cv_stack_to_lab_negate cv_word_alloc_canonize_moves cv_word_alloc_even_list cv_word_alloc_every_even_colour cv_word_alloc_get_coalescecost cv_word_alloc_get_live_exp cv_word_alloc_get_spillcost cv_word_alloc_heu_max_all cv_word_alloc_heu_merge_call cv_word_alloc_list_next_var_rename cv_word_alloc_next_var_rename cv_word_alloc_numset_list_insert cv_word_alloc_option_lookup cv_word_alloc_total_colour cv_word_inst_pull_ops cv_word_simp_const_fp_move_cs cv_word_simp_dest_If cv_word_simp_dest_Seq cv_word_simp_push_out_if cv_word_to_stack_format_var cv_word_to_stack_handler_slots cv_word_to_stack_insert_bitmap cv_word_to_stack_perf_rbp cv_word_to_stack_perf_rsp cv_word_to_stack_stack_arg_count map_pair)
open basis_cv (cv_misc_append cv_misc_max3 cv_misc_tlookup cv_mlstring_explode cv_rich_list_MAX_LIST cv_sptree_fromAList)
open cv_std (cv_delete cv_fromList cv_inter cv_list_insert cv_lrnext cv_mk_BN cv_mk_BS cv_oEL cv_toAList cv_union)
open data_to_word (lookup_mem)
open int_bitwise (int_and int_or int_xor)
open labLang (sec)
open sptree (delete filter_v lookup map mapi mapi0)
open stackLang (Inst store_name)
open stack_rawcall (comp_top)
open stack_to_lab (prog_to_section)
open to_data_cv (cv_FILTER_lam_IS_SOME_lookup cv_backend_common_is_exn_tag)
open wordLang (exp)
open word_alloc (add1_lhs_reg add1_rhs_reg apply_nummap_key apply_nummaps_key fake_move get_coalescecost get_spillcost option_lookup total_colour)
open word_inst (is_const rm_const)
open word_simp (is_gc_const)
open word_to_stack (format_var wRegWrite1 wRegWrite2)


/- HOL4: ∀cv_cur_ssa cv_tgt_ssa cv_ns.
    cv_word_alloc_ssa_reconcile cv_cur_ssa cv_tgt_ssa cv_ns =
    (let
       cv0 = cv_map_fst (cv_toAList cv_ns);
       cv1 =
         cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_FLAT (cv_MAP_lam_LET_lam_option_CASE_NI cv0 cv_cur_ssa cv_tgt_ssa))
     in
       cv_if (cv_eq cv1 (cv$Num 0)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) cv1))) -/
def cv_word_alloc_ssa_reconcile (cv_cur_ssa : cv) (cv_tgt_ssa : cv) (cv_ns : cv) : cv :=
  let cv0 := cv_map_fst (cv_toAList cv_ns);
  let cv1 :=
    cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_FLAT (cv_MAP_lam_LET_lam_option_CASE_NI cv0 cv_cur_ssa cv_tgt_ssa));
  cv_if (cv_eq cv1 (cv.Num 0)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) cv1))

/- HOL4: ∀cv_x_names cv_y_v0.
    cv_apply_nummap_key_option_lookup cv_x_names cv_y_v0 =
    cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList cv_x_names) cv_y_v0) -/
def cv_apply_nummap_key_option_lookup (cv_x_names : cv) (cv_y_v0 : cv) : cv :=
  cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList cv_x_names) cv_y_v0)

/- HOL4: ∀cv_x_names cv_y_v0.
    cv_apply_nummaps_key_option_looku cv_x_names cv_y_v0 =
    cv$Pair (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList (cv_fst cv_x_names)) cv_y_v0))
      (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList (cv_snd cv_x_names)) cv_y_v0)) -/
def cv_apply_nummaps_key_option_looku (cv_x_names : cv) (cv_y_v0 : cv) : cv :=
  cv.Pair (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList (cv_fst cv_x_names)) cv_y_v0))
    (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___op (cv_toAList (cv_snd cv_x_names)) cv_y_v0))

/- HOL4: ∀cv_v cv_b.
    cv_word_alloc_priority cv_v cv_b =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv_if cv_b (cv$Num 1) (cv$Num 2))
         (cv_if (cv_ispair (cv_snd cv_v)) (cv_if cv_b (cv$Num 2) (cv$Num 1)) (cv$Num 0))) (cv$Num 1) -/
def cv_word_alloc_priority (cv_v : cv) (cv_b : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_if cv_b (cv.Num 1) (cv.Num 2))
      (cv_if (cv_ispair (cv_snd cv_v)) (cv_if cv_b (cv.Num 2) (cv.Num 1)) (cv.Num 0)))
    (cv.Num 1)

/- HOL4: ∀cv_v cv_ssa_R cv_ssa_L cv_prio cv_na.
    cv_word_alloc_fake_moves cv_prio cv_v cv_ssa_L cv_ssa_R cv_na =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_word_alloc_fake_moves cv_prio (cv_snd cv_v) cv_ssa_L cv_ssa_R cv_na
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                    (let
                       cv1 = cv_lookup (cv_fst cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv0))));
                       cv2 = cv_lookup (cv_fst cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv0))));
                       cv3 = cv$Pair cv1 cv2
                     in
                       cv_if (cv_ispair cv3)
                         (cv_if (cv_ispair (cv_fst cv3))
                            (cv_if (cv_ispair (cv_snd cv3))
                               (cv$Pair (cv_fst cv0)
                                  (cv$Pair (cv_fst (cv_snd cv0))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                               (let
                                  cv4 =
                                    cv$Pair (cv$Num 9)
                                      (cv$Pair (cv_fst cv0)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_word_alloc_priority cv_prio (cv$Num 1))
                                               (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_fst cv3)))
                                                  (cv$Num 0)))));
                                  cv5 =
                                    cv$Pair (cv$Num 9)
                                      (cv$Pair (cv_fst (cv_snd cv0))
                                         (cv_word_alloc_fake_move (cv_fst (cv_snd (cv_snd cv0)))))
                                in
                                  cv$Pair cv4
                                    (cv$Pair cv5
                                       (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 4))
                                          (cv$Pair
                                             (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                            (cv_if (cv_ispair (cv_snd cv3))
                               (let
                                  cv4 =
                                    cv$Pair (cv$Num 9)
                                      (cv$Pair (cv_fst cv0) (cv_word_alloc_fake_move (cv_fst (cv_snd (cv_snd cv0)))));
                                  cv5 =
                                    cv$Pair (cv$Num 9)
                                      (cv$Pair (cv_fst (cv_snd cv0))
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_word_alloc_priority cv_prio (cv$Num 0))
                                               (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv3)))
                                                  (cv$Num 0)))))
                                in
                                  cv$Pair cv4
                                    (cv$Pair cv5
                                       (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 4))
                                          (cv$Pair
                                             (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                               (cv$Pair (cv_fst cv0)
                                  (cv$Pair (cv_fst (cv_snd cv0))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_na (cv$Pair cv_ssa_L cv_ssa_R)))) -/
def cv_word_alloc_fake_moves : cv → cv → cv → cv → cv → cv
  | cv_prio, cv_v, cv_ssa_L, cv_ssa_R, cv_na =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_word_alloc_fake_moves cv_prio (cv_snd cv_v) cv_ssa_L cv_ssa_R cv_na;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
              (let cv1 := cv_lookup (cv_fst cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv0))));
              let cv2 := cv_lookup (cv_fst cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv0))));
              let cv3 := cv.Pair cv1 cv2;
              cv_if (cv_ispair cv3)
                (cv_if (cv_ispair (cv_fst cv3))
                  (cv_if (cv_ispair (cv_snd cv3))
                    (cv.Pair (cv_fst cv0)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                    (let cv4 :=
                      cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst cv0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_word_alloc_priority cv_prio (cv.Num 1))
                              (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_fst cv3))) (cv.Num 0)))));
                    let cv5 :=
                      cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_word_alloc_fake_move (cv_fst (cv_snd (cv_snd cv0)))));
                    cv.Pair cv4
                      (cv.Pair cv5
                        (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 4))
                          (cv.Pair
                            (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                              (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                  (cv_if (cv_ispair (cv_snd cv3))
                    (let cv4 :=
                      cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_word_alloc_fake_move (cv_fst (cv_snd (cv_snd cv0)))));
                    let cv5 :=
                      cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd cv0))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_word_alloc_priority cv_prio (cv.Num 0))
                              (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv3))) (cv.Num 0)))));
                    cv.Pair cv4
                      (cv.Pair cv5
                        (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 4))
                          (cv.Pair
                            (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                              (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                    (cv.Pair (cv_fst cv0)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_na (cv.Pair cv_ssa_L cv_ssa_R)))
  termination_by _ v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_v cv_ssa_R cv_ssa_L cv_na.
    cv_word_alloc_merge_moves cv_v cv_ssa_L cv_ssa_R cv_na =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_word_alloc_merge_moves (cv_snd cv_v) cv_ssa_L cv_ssa_R cv_na
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                    (let
                       cv1 = cv_lookup (cv_fst cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv0))));
                       cv2 = cv_lookup (cv_fst cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv0))));
                       cv3 = cv$Pair cv1 cv2
                     in
                       cv_if (cv_ispair cv3)
                         (cv_if (cv_ispair (cv_fst cv3))
                            (cv_if (cv_ispair (cv_snd cv3))
                               (cv_if (cv_eq (cv_snd (cv_fst cv3)) (cv_snd (cv_snd cv3)))
                                  (cv$Pair (cv_fst cv0)
                                     (cv$Pair (cv_fst (cv_snd cv0))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                  (let
                                     cv4 = cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_fst cv3));
                                     cv5 = cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv3))
                                   in
                                     cv$Pair (cv$Pair cv4 (cv_fst cv0))
                                       (cv$Pair (cv$Pair cv5 (cv_fst (cv_snd cv0)))
                                          (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 4))
                                             (cv$Pair
                                                (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                   (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                               (cv$Pair (cv_fst cv0)
                                  (cv$Pair (cv_fst (cv_snd cv0))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                            (cv$Pair (cv_fst cv0)
                               (cv$Pair (cv_fst (cv_snd cv0))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_na (cv$Pair cv_ssa_L cv_ssa_R)))) -/
def cv_word_alloc_merge_moves : cv → cv → cv → cv → cv
  | cv_v, cv_ssa_L, cv_ssa_R, cv_na =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_word_alloc_merge_moves (cv_snd cv_v) cv_ssa_L cv_ssa_R cv_na;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
              (let cv1 := cv_lookup (cv_fst cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv0))));
              let cv2 := cv_lookup (cv_fst cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv0))));
              let cv3 := cv.Pair cv1 cv2;
              cv_if (cv_ispair cv3)
                (cv_if (cv_ispair (cv_fst cv3))
                  (cv_if (cv_ispair (cv_snd cv3))
                    (cv_if (cv_eq (cv_snd (cv_fst cv3)) (cv_snd (cv_snd cv3)))
                      (cv.Pair (cv_fst cv0)
                        (cv.Pair (cv_fst (cv_snd cv0))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                      (let cv4 := cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_fst cv3));
                      let cv5 := cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv3));
                      cv.Pair (cv.Pair cv4 (cv_fst cv0))
                        (cv.Pair (cv.Pair cv5 (cv_fst (cv_snd cv0)))
                          (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 4))
                            (cv.Pair
                              (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_insert (cv_fst cv_v) (cv_fst (cv_snd (cv_snd cv0)))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                    (cv.Pair (cv_fst cv0)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                  (cv.Pair (cv_fst cv0)
                    (cv.Pair (cv_fst (cv_snd cv0))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_na (cv.Pair cv_ssa_L cv_ssa_R)))
  termination_by v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_prio cv_ssa_L cv_ssa_R cv_na.
    cv_word_alloc_fix_inconsistencies cv_prio cv_ssa_L cv_ssa_R cv_na =
    (let
       cv0 = cv_map_fst (cv_toAList (cv_union cv_ssa_L cv_ssa_R));
       cv1 = cv_word_alloc_merge_moves cv0 cv_ssa_L cv_ssa_R cv_na
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_ispair (cv_snd cv1))
            (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                  (let
                     cv2 =
                       cv_word_alloc_fake_moves cv_prio cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                         (cv_snd (cv_snd (cv_snd (cv_snd cv1)))) (cv_fst (cv_snd (cv_snd cv1)))
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_ispair (cv_snd cv2))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_word_alloc_priority cv_prio (cv$Num 1)) (cv_fst cv1)))
                                         (cv_fst cv2)))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv_word_alloc_priority cv_prio (cv$Num 0))
                                                  (cv_fst (cv_snd cv1)))) (cv_fst (cv_snd cv2))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv2))) (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_word_alloc_fix_inconsistencies (cv_prio : cv) (cv_ssa_L : cv) (cv_ssa_R : cv) (cv_na : cv) : cv :=
  let cv0 := cv_map_fst (cv_toAList (cv_union cv_ssa_L cv_ssa_R));
  let cv1 := cv_word_alloc_merge_moves cv0 cv_ssa_L cv_ssa_R cv_na;
  cv_if (cv_ispair cv1)
    (cv_if (cv_ispair (cv_snd cv1))
      (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
          (let cv2 :=
            cv_word_alloc_fake_moves cv_prio cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
              (cv_snd (cv_snd (cv_snd (cv_snd cv1)))) (cv_fst (cv_snd (cv_snd cv1)));
          cv_if (cv_ispair cv2)
            (cv_if (cv_ispair (cv_snd cv2))
              (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
                  (cv.Pair
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_word_alloc_priority cv_prio (cv.Num 1)) (cv_fst cv1)))
                        (cv_fst cv2)))
                    (cv.Pair
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_word_alloc_priority cv_prio (cv.Num 0)) (cv_fst (cv_snd cv1))))
                          (cv_fst (cv_snd cv2))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv2))) (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_ssa.
    cv_word_alloc_force_rename cv_v cv_ssa =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_word_alloc_force_rename (cv_snd cv_v) (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) cv_ssa))
         (cv$Num 0)) cv_ssa -/
def cv_word_alloc_force_rename (cv_v : cv) (cv_ssa : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_word_alloc_force_rename (cv_snd cv_v) (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) cv_ssa))
      (cv.Num 0))
    cv_ssa

/- HOL4: ∀cv_ssa cv_n cv_ls.
    cv_word_alloc_list_next_var_rename_move cv_ssa cv_n cv_ls =
    (let
       cv0 = cv_MAP_option_lookup cv_ls cv_ssa;
       cv1 = cv_word_alloc_list_next_var_rename cv_ls cv_ssa cv_n
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_ispair (cv_snd cv1))
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_ZIP (cv$Pair (cv_fst cv1) cv0))))
               (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_alloc_list_next_var_rename_move (cv_ssa : cv) (cv_n : cv) (cv_ls : cv) : cv :=
  let cv0 := cv_MAP_option_lookup cv_ls cv_ssa;
  let cv1 := cv_word_alloc_list_next_var_rename cv_ls cv_ssa cv_n;
  cv_if (cv_ispair cv1)
    (cv_if (cv_ispair (cv_snd cv1))
      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_ZIP (cv.Pair (cv_fst cv1) cv0))))
        (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_names cv_exit_names cv_ssa cv_na.
    cv_word_alloc_loop_setup cv_names cv_exit_names cv_ssa cv_na =
    (let
       cv0 = cv_map_fst (cv_toAList (cv_union cv_names cv_exit_names));
       cv1 = cv_FILTER_lam___lookup_NONE cv0 cv_ssa;
       cv2 = cv_FILTER_lam_IS_SOME_lookup cv0 cv_ssa;
       cv3 = cv_word_alloc_list_next_var_rename cv1 cv_ssa cv_na
     in
       cv_if (cv_ispair cv3)
         (cv_if (cv_ispair (cv_snd cv3))
            (let
               cv4 = cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (cv_MAP_lam_fake_move (cv_fst cv3)) (cv$Num 0);
               cv5 = cv_word_alloc_list_next_var_rename_move (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)) cv2
             in
               cv_if (cv_ispair cv5)
                 (cv_if (cv_ispair (cv_snd cv5))
                    (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair cv4 (cv_fst cv5)))
                       (cv$Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_word_alloc_loop_setup (cv_names : cv) (cv_exit_names : cv) (cv_ssa : cv) (cv_na : cv) : cv :=
  let cv0 := cv_map_fst (cv_toAList (cv_union cv_names cv_exit_names));
  let cv1 := cv_FILTER_lam___lookup_NONE cv0 cv_ssa;
  let cv2 := cv_FILTER_lam_IS_SOME_lookup cv0 cv_ssa;
  let cv3 := cv_word_alloc_list_next_var_rename cv1 cv_ssa cv_na;
  cv_if (cv_ispair cv3)
    (cv_if (cv_ispair (cv_snd cv3))
      (let cv4 := cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (cv_MAP_lam_fake_move (cv_fst cv3)) (cv.Num 0);
      let cv5 := cv_word_alloc_list_next_var_rename_move (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)) cv2;
      cv_if (cv_ispair cv5)
        (cv_if (cv_ispair (cv_snd cv5))
          (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair cv4 (cv_fst cv5)))
            (cv.Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_el cv_er.
    cv_word_alloc_mk_prio cv_el cv_er =
    cv_if (cv_eq cv_el (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0)))
      (cv_if (cv_eq cv_er (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv$Num 0)) -/
def cv_word_alloc_mk_prio (cv_el : cv) (cv_er : cv) : cv :=
  cv_if (cv_eq cv_el (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0)))
    (cv_if (cv_eq cv_er (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv.Num 0))

/- HOL4: (∀cv_v cv_t.
     cv_word_alloc_ssa_cc_trans_exp cv_t cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_backend_cv_ssa_cc_trans_exp_list cv_t (cv_snd (cv_snd cv_v))))))
          (cv$Pair (cv$Num 3) (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_snd cv_v))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv_snd cv_v))
             (cv$Pair (cv$Num 1) (cv_word_alloc_option_lookup cv_t (cv_snd cv_v))))
          (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)))) ∧
  ∀cv_v cv_t.
    cv_backend_cv_ssa_cc_trans_exp_list cv_t cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_fst cv_v))
         (cv_backend_cv_ssa_cc_trans_exp_list cv_t (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_word_alloc_ssa_cc_trans_exp (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv_backend_cv_ssa_cc_trans_exp_list cv_t (cv_snd (cv_snd cv_v))))))
      (cv.Pair (cv.Num 3) (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_snd cv_v))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v))
        (cv.Pair (cv.Num 1) (cv_word_alloc_option_lookup cv_t (cv_snd cv_v))))
      (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)))
def cv_backend_cv_ssa_cc_trans_exp_list (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_word_alloc_ssa_cc_trans_exp cv_t (cv_fst cv_v))
      (cv_backend_cv_ssa_cc_trans_exp_list cv_t (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_bits cv_v cv_ssa cv_na.
    cv_word_alloc_ssa_cc_trans_inst cv_bits cv_v cv_ssa cv_na =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 15)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 14)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na)))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (let
                              cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            in
                              cv$Pair
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv$Num 13)
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair cv0 (cv$Num 0))))))
                                (cv$Pair cv_ssa cv_na))
                           (let
                              cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                              cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                            in
                              cv_if (cv_eq cv0 cv1)
                                (let
                                   cv2 =
                                     cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                                 in
                                   cv_if (cv_ispair cv2)
                                     (cv_if (cv_ispair (cv_snd cv2))
                                        (let
                                           cv3 =
                                             cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst cv2) cv1) (cv$Num 0)))
                                         in
                                           cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair cv3
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 13)
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                               (cv$Pair cv0 (cv_fst cv2))))))))
                                             (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))) (cv$Num 0))
                                     (cv$Num 0))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 13)
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair cv0 cv1)))))
                                   (cv$Pair cv_ssa cv_na))))
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (let
                              cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                            in
                              cv_if (cv_ispair cv0)
                                (cv_if (cv_ispair (cv_snd cv0))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 12)
                                               (cv$Pair (cv_fst cv0)
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                     (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                      (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                           (let
                              cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                            in
                              cv_if (cv_ispair cv0)
                                (cv_if (cv_ispair (cv_snd cv0))
                                   (let
                                      cv1 =
                                        cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))
                                    in
                                      cv_if (cv_ispair cv1)
                                        (cv_if (cv_ispair (cv_snd cv1))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 2)
                                                 (cv$Pair (cv$Num 4)
                                                    (cv$Pair (cv$Num 12)
                                                       (cv$Pair (cv_fst cv0)
                                                          (cv$Pair (cv_fst cv1) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                              (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 11)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 8)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na)))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na)))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair cv_ssa cv_na))
                        (let
                           cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv0)
                             (cv_if (cv_ispair (cv_snd cv0))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv_fst cv0)
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                   (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv0)
                             (cv_if (cv_ispair (cv_snd cv0))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_fst cv0)
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                   (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (let
                              cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                            in
                              cv_if (cv_ispair cv0)
                                (cv_if (cv_ispair (cv_snd cv0))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv_fst cv0)
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                     (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                      (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 7)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv$Pair cv_ssa cv_na)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na))
                        (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 5)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv$Pair cv_ssa cv_na)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv$Pair cv_ssa cv_na)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv_fst cv1) (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                   (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Pair cv_ssa cv_na))
                        (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_fst cv1) (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                   (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_fst cv1) (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                   (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv2 = cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 0) cv0) (cv$Num 0)));
                           cv3 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv3)
                             (cv_if (cv_ispair (cv_snd cv3))
                                (let
                                   cv4 =
                                     cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv3))
                                       (cv_snd (cv_snd cv3))
                                 in
                                   cv_if (cv_ispair cv4)
                                     (cv_if (cv_ispair (cv_snd cv4))
                                        (let
                                           cv5 =
                                             cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 6))
                                                     (cv$Pair (cv$Pair (cv_fst cv4) (cv$Num 0)) (cv$Num 0))))
                                         in
                                           cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair cv2
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) cv1))))))
                                                         cv5)))) (cv$Pair (cv_fst (cv_snd cv4)) (cv_snd (cv_snd cv4))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv2)
                             (cv_if (cv_ispair (cv_snd cv2))
                                (let
                                   cv3 =
                                     cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))
                                 in
                                   cv_if (cv_ispair cv3)
                                     (cv_if (cv_ispair (cv_snd cv3))
                                        (let
                                           cv4 =
                                             cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 0)) (cv$Num 0)))
                                         in
                                           cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair (cv_fst cv2) (cv$Pair cv0 (cv$Pair cv1 (cv$Num 0)))))))
                                                   cv4)) (cv$Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (let
                                cv3 =
                                  cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))
                              in
                                cv_if (cv_ispair cv3)
                                  (cv_if (cv_ispair (cv_snd cv3))
                                     (let
                                        cv4 =
                                          cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 0)) (cv$Num 0)))
                                      in
                                        cv$Pair
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv_fst cv2) (cv$Pair cv0 (cv$Pair cv1 (cv$Num 0)))))))
                                                cv4)) (cv$Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)))) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (let
                                cv3 =
                                  cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))
                              in
                                cv_if (cv_ispair cv3)
                                  (cv_if (cv_ispair (cv_snd cv3))
                                     (let
                                        cv4 =
                                          cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 0)) (cv$Num 0)))
                                      in
                                        cv$Pair
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 6)
                                                         (cv$Pair (cv_fst cv2) (cv$Pair cv0 (cv$Pair cv1 (cv$Num 0)))))))
                                                cv4)) (cv$Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)))) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv2 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv3)
                          (cv_if (cv_ispair (cv_snd cv3))
                             (let
                                cv4 =
                                  cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 0) cv2) (cv$Num 0)));
                                cv5 =
                                  cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))
                              in
                                cv_if (cv_ispair cv5)
                                  (cv_if (cv_ispair (cv_snd cv5))
                                     (let
                                        cv6 =
                                          cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv_fst cv5) (cv$Num 0)) (cv$Num 0)))
                                      in
                                        cv$Pair
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair cv4
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair (cv_fst cv3)
                                                                  (cv$Pair cv0 (cv$Pair cv1 (cv$Num 0))))))) cv6))))
                                          (cv$Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5)))) (cv$Num 0)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 =
                             cv_word_alloc_option_lookup cv_ssa
                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                           cv2 =
                             cv_word_alloc_option_lookup cv_ssa
                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                           cv3 =
                             cv$Pair (cv$Num 1)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv$Pair (cv$Num 6) cv0) (cv$Pair (cv$Pair (cv$Num 0) cv1) (cv$Num 0))));
                           cv4 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv4)
                             (cv_if (cv_ispair (cv_snd cv4))
                                (let
                                   cv5 =
                                     cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv4))
                                       (cv_snd (cv_snd cv4))
                                 in
                                   cv_if (cv_ispair cv5)
                                     (cv_if (cv_ispair (cv_snd cv5))
                                        (let
                                           cv6 =
                                             cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv_fst cv4) (cv$Num 6))
                                                     (cv$Pair (cv$Pair (cv_fst cv5) (cv$Num 0)) (cv$Num 0))))
                                         in
                                           cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair cv3
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 6)
                                                                        (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) cv2)))))))
                                                         cv6)))) (cv$Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv2 =
                             cv$Pair (cv$Num 1)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv$Pair (cv$Num 0) cv0) (cv$Pair (cv$Pair (cv$Num 4) cv1) (cv$Num 0))));
                           cv3 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv3)
                             (cv_if (cv_ispair (cv_snd cv3))
                                (let
                                   cv4 =
                                     cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))
                                 in
                                   cv_if (cv_ispair cv4)
                                     (cv_if (cv_ispair (cv_snd cv4))
                                        (let
                                           cv5 =
                                             cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv_fst cv4) (cv$Num 0))
                                                     (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 6)) (cv$Num 0))))
                                         in
                                           cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair cv2
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 4)))))))
                                                         cv5)))) (cv$Pair (cv_fst (cv_snd cv4)) (cv_snd (cv_snd cv4))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                        cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (cv$Pair
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv2) (cv$Pair cv0 cv1)))))
                                (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (let
                           cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                               (cv$Pair (cv_fst cv1)
                                                  (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                   (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (let
                              cv0 =
                                cv_word_alloc_option_lookup cv_ssa
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                              cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                              cv2 =
                                cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 8) cv0) (cv$Num 0)));
                              cv3 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                            in
                              cv_if (cv_ispair cv3)
                                (cv_if (cv_ispair (cv_snd cv3))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair cv2
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Num 1)
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                        (cv$Pair (cv_fst cv3)
                                                           (cv$Pair cv1 (cv$Pair (cv$Num 0) (cv$Num 8))))))))))
                                      (cv$Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)))) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (let
                              cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                              cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                            in
                              cv_if (cv_ispair cv1)
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                  (cv$Pair (cv_fst cv1)
                                                     (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                      (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (let
                                 cv0 =
                                   cv_word_alloc_option_lookup cv_ssa
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                                 cv1 =
                                   cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                                 cv2 =
                                   cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na
                               in
                                 cv_if (cv_ispair cv2)
                                   (cv_if (cv_ispair (cv_snd cv2))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                     (cv$Pair (cv_fst cv2) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv0)))))))
                                         (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0))
                              (cv$Num 0))) (cv$Num 0)))))
            (let
               cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd cv_v)))))
                       (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))))
      (cv$Pair (cv$Num 0) (cv$Pair cv_ssa cv_na)) -/
def cv_word_alloc_ssa_cc_trans_inst (cv_bits : cv) (cv_v : cv) (cv_ssa : cv) (cv_na : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na)))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                  cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 13) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv0 (cv.Num 0))))))
                    (cv.Pair cv_ssa cv_na))
                  (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                  let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                  cv_if (cv_eq cv0 cv1)
                    (let cv2 := cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                        (let cv3 :=
                          cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst cv2) cv1) (cv.Num 0)));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair cv3
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 13)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv0 (cv_fst cv2))))))))
                          (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 13) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv0 cv1)))))
                      (cv.Pair cv_ssa cv_na))))
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 12)
                              (cv.Pair (cv_fst cv0)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                      (let cv1 :=
                        cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv0))
                          (cv_snd (cv_snd cv0));
                      cv_if (cv_ispair cv1)
                        (cv_if (cv_ispair (cv_snd cv1))
                          (cv.Pair
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 12)
                                  (cv.Pair (cv_fst cv0)
                                    (cv.Pair (cv_fst cv1) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                            (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na)))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na)))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair cv_ssa cv_na))
                (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst cv0)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 7) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 5) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_fst cv1) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Pair cv_ssa cv_na))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst cv1) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst cv1) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv2 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) cv0) (cv.Num 0)));
                let cv3 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                cv_if (cv_ispair cv3)
                  (cv_if (cv_ispair (cv_snd cv3))
                    (let cv4 :=
                      cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv3))
                        (cv_snd (cv_snd cv3));
                    cv_if (cv_ispair cv4)
                      (cv_if (cv_ispair (cv_snd cv4))
                        (let cv5 :=
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 6))
                                (cv.Pair (cv.Pair (cv_fst cv4) (cv.Num 0)) (cv.Num 0))));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair cv2
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) cv1))))))
                                  cv5))))
                          (cv.Pair (cv_fst (cv_snd cv4)) (cv_snd (cv_snd cv4))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (let cv3 :=
                      cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2));
                    cv_if (cv_ispair cv3)
                      (cv_if (cv_ispair (cv_snd cv3))
                        (let cv4 :=
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 0)) (cv.Num 0)));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 8) (cv.Pair (cv_fst cv2) (cv.Pair cv0 (cv.Pair cv1 (cv.Num 0)))))))
                              cv4))
                          (cv.Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)))
              (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (let cv3 :=
                    cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2));
                  cv_if (cv_ispair cv3)
                    (cv_if (cv_ispair (cv_snd cv3))
                      (let cv4 :=
                        cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 0)) (cv.Num 0)));
                      cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 7) (cv.Pair (cv_fst cv2) (cv.Pair cv0 (cv.Pair cv1 (cv.Num 0)))))))
                            cv4))
                        (cv.Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (let cv3 :=
                    cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2));
                  cv_if (cv_ispair cv3)
                    (cv_if (cv_ispair (cv_snd cv3))
                      (let cv4 :=
                        cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 0)) (cv.Num 0)));
                      cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 6) (cv.Pair (cv_fst cv2) (cv.Pair cv0 (cv.Pair cv1 (cv.Num 0)))))))
                            cv4))
                        (cv.Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv2 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
              cv_if (cv_ispair cv3)
                (cv_if (cv_ispair (cv_snd cv3))
                  (let cv4 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) cv2) (cv.Num 0)));
                  let cv5 :=
                    cv_word_alloc_next_var_rename (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3));
                  cv_if (cv_ispair cv5)
                    (cv_if (cv_ispair (cv_snd cv5))
                      (let cv6 :=
                        cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_fst cv5) (cv.Num 0)) (cv.Num 0)));
                      cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair cv4
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 5) (cv.Pair (cv_fst cv3) (cv.Pair cv0 (cv.Pair cv1 (cv.Num 0)))))))
                                cv6))))
                        (cv.Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 :=
                  cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                let cv2 :=
                  cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                let cv3 :=
                  cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 6) cv0) (cv.Pair (cv.Pair (cv.Num 0) cv1) (cv.Num 0))));
                let cv4 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                cv_if (cv_ispair cv4)
                  (cv_if (cv_ispair (cv_snd cv4))
                    (let cv5 :=
                      cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv4))
                        (cv_snd (cv_snd cv4));
                    cv_if (cv_ispair cv5)
                      (cv_if (cv_ispair (cv_snd cv5))
                        (let cv6 :=
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv_fst cv4) (cv.Num 6))
                                (cv.Pair (cv.Pair (cv_fst cv5) (cv.Num 0)) (cv.Num 0))));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair cv3
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) cv2)))))))
                                  cv6))))
                          (cv.Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv2 :=
                  cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 0) cv0) (cv.Pair (cv.Pair (cv.Num 4) cv1) (cv.Num 0))));
                let cv3 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv3)
                  (cv_if (cv_ispair (cv_snd cv3))
                    (let cv4 :=
                      cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv3))
                        (cv_snd (cv_snd cv3));
                    cv_if (cv_ispair cv4)
                      (cv_if (cv_ispair (cv_snd cv4))
                        (let cv5 :=
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv_fst cv4) (cv.Num 0))
                                (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 6)) (cv.Num 0))));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair cv2
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 4)))))))
                                  cv5))))
                          (cv.Pair (cv_fst (cv_snd cv4)) (cv_snd (cv_snd cv4))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)))
              (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv2) (cv.Pair cv0 cv1)))))
                    (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv.Pair (cv_fst cv1) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (let cv0 :=
                    cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                  let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                  let cv2 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 8) cv0) (cv.Num 0)));
                  let cv3 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                  cv_if (cv_ispair cv3)
                    (cv_if (cv_ispair (cv_snd cv3))
                      (cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair cv2
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv.Pair (cv_fst cv3) (cv.Pair cv1 (cv.Pair (cv.Num 0) (cv.Num 8))))))))))
                        (cv.Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                  let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv.Pair (cv_fst cv1)
                                  (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (let cv0 :=
                      cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                    let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                    let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa cv_na;
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                  (cv.Pair (cv_fst cv2) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv0)))))))
                          (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na;
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_ssa cv_na))

/- HOL4: ∀cv_v cv_ssa cv_na cv_lt cv_bits.
    cv_word_alloc_ssa_cc_trans cv_bits cv_v cv_ssa cv_na cv_lt =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (cv$Pair
                                (cv$Pair (cv$Num 25)
                                   (cv$Pair (cv_fst cv2)
                                      (cv$Pair cv0
                                         (cv$Pair cv1
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd (cv_snd cv_v)))
                      in
                        cv_if
                          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 4)) (cv$Num 1)
                             (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 5)) (cv$Num 1)
                                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 6)) (cv$Num 1)
                                   (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 7)))))
                          (cv$Pair
                             (cv$Pair (cv$Num 24)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)))) cv0)))
                             (cv$Pair cv_ssa cv_na))
                          (let
                             cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                           in
                             cv_if (cv_ispair cv1)
                               (cv_if (cv_ispair (cv_snd cv1))
                                  (cv$Pair
                                     (cv$Pair (cv$Num 24) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv1) cv0)))
                                     (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))))
                  (let
                     cv0 =
                       cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
                     cv1 = cv_map_fst (cv_toAList cv0);
                     cv2 = cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv$Num 2)) cv1
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_ispair (cv_snd cv2))
                          (let
                             cv3 =
                               cv_apply_nummaps_key_option_looku
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst (cv_snd cv2));
                             cv4 = cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd cv_v)));
                             cv5 =
                               cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                             cv6 =
                               cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                             cv7 =
                               cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                             cv8 = cv_inter (cv_fst (cv_snd cv2)) cv0;
                             cv9 =
                               cv_word_alloc_list_next_var_rename_move cv8 (cv_add (cv_snd (cv_snd cv2)) (cv$Num 2)) cv1
                           in
                             cv_if (cv_ispair cv9)
                               (cv_if (cv_ispair (cv_snd cv9))
                                  (let
                                     cv10 =
                                       cv$Pair (cv$Num 9)
                                         (cv$Pair (cv_fst cv2)
                                            (cv$Pair (cv$Num 9)
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 1)
                                                     (cv$Pair (cv$Num 1)
                                                        (cv$Pair (cv$Pair (cv$Num 2) cv4)
                                                           (cv$Pair (cv$Pair (cv$Num 4) cv5)
                                                              (cv$Pair (cv$Pair (cv$Num 6) cv6)
                                                                 (cv$Pair (cv$Pair (cv$Num 8) cv7) (cv$Num 0)))))))
                                                  (cv$Pair (cv$Num 9)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 23)
                                                           (cv$Pair (cv_fst (cv_snd cv_v))
                                                              (cv$Pair (cv$Num 2)
                                                                 (cv$Pair (cv$Num 4)
                                                                    (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) cv3))))))
                                                        (cv_fst cv9))))))
                                   in
                                     cv$Pair cv10 (cv$Pair (cv_fst (cv_snd cv9)) (cv_snd (cv_snd cv9)))) (cv$Num 0))
                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd cv_v));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd cv_v))
                      in
                        cv$Pair (cv$Pair (cv$Num 22) (cv$Pair cv0 cv1)) (cv$Pair cv_ssa cv_na))
                     (let
                        cv0 =
                          cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
                        cv1 = cv_map_fst (cv_toAList cv0);
                        cv2 = cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv$Num 2)) cv1
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (let
                                cv3 =
                                  cv_apply_nummaps_key_option_looku
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst (cv_snd cv2));
                                cv4 = cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv_v));
                                cv5 = cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd cv_v)));
                                cv6 =
                                  cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                                cv7 =
                                  cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                                cv8 =
                                  cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                                cv9 = cv_inter (cv_fst (cv_snd cv2)) cv0;
                                cv10 =
                                  cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv9
                                    (cv_add (cv_snd (cv_snd cv2)) (cv$Num 2))
                              in
                                cv_if (cv_ispair cv10)
                                  (cv_if (cv_ispair (cv_snd cv10))
                                     (let
                                        cv11 =
                                          cv_word_alloc_list_next_var_rename_move (cv_fst (cv_snd cv10))
                                            (cv_snd (cv_snd cv10)) cv1
                                      in
                                        cv_if (cv_ispair cv11)
                                          (cv_if (cv_ispair (cv_snd cv11))
                                             (let
                                                cv12 =
                                                  cv$Pair (cv$Num 9)
                                                    (cv$Pair (cv_fst cv2)
                                                       (cv$Pair (cv$Num 9)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 1)
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair (cv$Pair (cv$Num 2) cv4)
                                                                      (cv$Pair (cv$Pair (cv$Num 4) cv5)
                                                                         (cv$Pair (cv$Pair (cv$Num 6) cv6) (cv$Num 0))))))
                                                             (cv$Pair (cv$Num 9)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 21)
                                                                      (cv$Pair (cv$Num 2)
                                                                         (cv$Pair (cv$Num 4)
                                                                            (cv$Pair (cv$Num 6)
                                                                               (cv$Pair cv7 (cv$Pair cv8 cv3))))))
                                                                   (cv$Pair (cv$Num 9)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 1)
                                                                            (cv$Pair (cv$Num 1)
                                                                               (cv$Pair
                                                                                  (cv$Pair (cv_fst cv10) (cv$Num 2))
                                                                                  (cv$Num 0)))) (cv_fst cv11))))))))
                                              in
                                                cv$Pair cv12 (cv$Pair (cv_fst (cv_snd cv11)) (cv_snd (cv_snd cv11))))
                                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                  (let
                     cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd cv_v))))
                             (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd cv_v)));
                        cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv$Pair (cv$Pair (cv$Num 19) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv1) cv0)))
                                (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_oEL (cv_snd cv_v) cv_lt
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                (let
                                   cv1 =
                                     cv_word_alloc_ssa_reconcile cv_ssa (cv_fst (cv_snd cv0))
                                       (cv_fst (cv_snd (cv_snd cv0)))
                                 in
                                   cv$Pair
                                     (cv_if (cv_eq cv1 (cv$Num 0)) (cv$Pair (cv$Num 17) (cv_snd cv_v))
                                        (cv$Pair (cv$Num 9) (cv$Pair cv1 (cv$Pair (cv$Num 17) (cv_snd cv_v)))))
                                     (cv$Pair cv_ssa cv_na)) (cv$Num 0)) (cv$Num 0))
                          (cv$Pair (cv$Pair (cv$Num 17) (cv_snd cv_v)) (cv$Pair cv_ssa cv_na))))
                  (let
                     cv0 = cv_oEL (cv_snd cv_v) cv_lt
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                             (let
                                cv1 =
                                  cv_word_alloc_ssa_reconcile cv_ssa (cv_fst (cv_snd cv0))
                                    (cv_snd (cv_snd (cv_snd cv0)))
                              in
                                cv$Pair
                                  (cv_if (cv_eq cv1 (cv$Num 0)) (cv$Pair (cv$Num 16) (cv_snd cv_v))
                                     (cv$Pair (cv$Num 9) (cv$Pair cv1 (cv$Pair (cv$Num 16) (cv_snd cv_v)))))
                                  (cv$Pair cv_ssa cv_na)) (cv$Num 0)) (cv$Num 0))
                       (cv$Pair (cv$Pair (cv$Num 16) (cv_snd cv_v)) (cv$Pair cv_ssa cv_na))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd cv_v));
                        cv1 = cv_MAP_option_lookup (cv_snd (cv_snd cv_v)) cv_ssa;
                        cv2 = cv_genlist_0_lam___2___1_LENGTH (cv_LENGTH cv1) (cv$Num 0);
                        cv3 = cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_ZIP (cv$Pair cv2 cv1)))
                      in
                        cv$Pair (cv$Pair (cv$Num 9) (cv$Pair cv3 (cv$Pair (cv$Num 15) (cv$Pair cv0 cv2))))
                          (cv$Pair cv_ssa cv_na))
                     (let
                        cv0 = cv_word_alloc_option_lookup cv_ssa (cv_snd cv_v);
                        cv1 = cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 2) cv0) (cv$Num 0)))
                      in
                        cv$Pair (cv$Pair (cv$Num 9) (cv$Pair cv1 (cv$Pair (cv$Num 14) (cv$Num 2))))
                          (cv$Pair cv_ssa cv_na)))
                  (let
                     cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                     cv1 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                     cv2 = cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_ssa cv_na
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_ispair (cv_snd cv2))
                          (let
                             cv3 =
                               cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))
                           in
                             cv_if (cv_ispair cv3)
                               (cv_if (cv_ispair (cv_snd cv3))
                                  (let
                                     cv4 =
                                       cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 4) cv0)
                                                     (cv$Pair (cv$Pair (cv$Num 6) cv1) (cv$Num 0)))))
                                            (cv$Pair (cv$Num 9)
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 13)
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv$Num 4)
                                                              (cv$Pair (cv$Num 6)
                                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                                  (cv$Pair (cv$Num 1)
                                                     (cv$Pair (cv$Num 1)
                                                        (cv$Pair (cv$Pair (cv_fst cv3) (cv$Num 4))
                                                           (cv$Pair (cv$Pair (cv_fst cv2) (cv$Num 6)) (cv$Num 0))))))))
                                   in
                                     cv$Pair cv4 (cv$Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3)))) (cv$Num 0))
                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (let
                        cv0 = cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)));
                        cv1 = cv_map_fst (cv_toAList cv0);
                        cv2 = cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv$Num 2)) cv1
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (let
                                cv3 = cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv_v));
                                cv4 = cv_apply_nummaps_key_option_looku (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv2));
                                cv5 = cv_inter (cv_fst (cv_snd cv2)) cv0;
                                cv6 =
                                  cv_word_alloc_list_next_var_rename_move cv5 (cv_add (cv_snd (cv_snd cv2)) (cv$Num 2))
                                    cv1
                              in
                                cv_if (cv_ispair cv6)
                                  (cv_if (cv_ispair (cv_snd cv6))
                                     (let
                                        cv7 =
                                          cv$Pair (cv$Num 9)
                                            (cv$Pair (cv_fst cv2)
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 1)
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv$Pair (cv$Num 2) cv3) (cv$Num 0))))
                                                     (cv$Pair (cv$Num 9)
                                                        (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 2) cv4))
                                                           (cv_fst cv6))))))
                                      in
                                        cv$Pair cv7 (cv$Pair (cv_fst (cv_snd cv6)) (cv_snd (cv_snd cv6)))) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 =
                          cv_word_alloc_loop_setup (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (let
                                cv1 = cv_apply_nummap_key_option_lookup (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0));
                                cv2 =
                                  cv_apply_nummap_key_option_lookup (cv_snd (cv_snd (cv_snd cv_v)))
                                    (cv_fst (cv_snd cv0));
                                cv3 = cv_inter (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv_v));
                                cv4 =
                                  cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd (cv_snd cv_v))) cv3
                                    (cv_snd (cv_snd cv0))
                                    (cv$Pair
                                       (cv$Pair (cv_fst (cv_snd cv0))
                                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))) cv_lt)
                              in
                                cv_if (cv_ispair cv4)
                                  (cv_if (cv_ispair (cv_snd cv4))
                                     (let
                                        cv5 =
                                          cv_word_alloc_ssa_reconcile (cv_fst (cv_snd cv4)) (cv_fst (cv_snd cv0))
                                            (cv_fst (cv_snd cv_v));
                                        cv6 =
                                          cv_if (cv_eq cv5 (cv$Num 0)) (cv_fst cv4)
                                            (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv4) cv5))
                                      in
                                        cv$Pair
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 11) (cv$Pair cv1 (cv$Pair cv6 cv2)))))
                                          (cv$Pair (cv_inter (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd cv_v))))
                                             (cv_snd (cv_snd cv4)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                  (let
                     cv0 = cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                     cv1 =
                       cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                         (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                         (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv$Num 0)
                               (cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv$Num 0));
                     cv2 =
                       cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_ssa cv_na
                         cv_lt
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_ispair (cv_snd cv2))
                          (let
                             cv3 =
                               cv_word_alloc_ssa_cc_trans cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 cv_ssa (cv_snd (cv_snd cv2)) cv_lt
                           in
                             cv_if (cv_ispair cv3)
                               (cv_if (cv_ispair (cv_snd cv3))
                                  (let
                                     cv4 = cv_word_alloc_mk_prio (cv_fst cv2) (cv_fst cv3);
                                     cv5 =
                                       cv_word_alloc_fix_inconsistencies cv4 (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv3))
                                         (cv_snd (cv_snd cv3))
                                   in
                                     cv_if (cv_ispair cv5)
                                       (cv_if (cv_ispair (cv_snd cv5))
                                          (cv_if (cv_ispair (cv_snd (cv_snd cv5)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                                      (cv$Pair cv0
                                                         (cv$Pair cv1
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv2) (cv_fst cv5)))
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair (cv_fst cv3) (cv_fst (cv_snd cv5)))))))))
                                                (cv$Pair (cv_snd (cv_snd (cv_snd cv5))) (cv_fst (cv_snd (cv_snd cv5)))))
                                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                       (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd cv_v)) cv_ssa cv_na cv_lt
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (let
                                cv1 =
                                  cv_word_alloc_ssa_cc_trans cv_bits (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv0))
                                    (cv_snd (cv_snd cv0)) cv_lt
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_if (cv_ispair (cv_snd cv1))
                                     (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1)))
                                        (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (let
                                       cv0 =
                                         cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                           (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                                       cv1 = cv_map_fst (cv_toAList cv0);
                                       cv2 =
                                         cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv$Num 2)) cv1
                                     in
                                       cv_if (cv_ispair cv2)
                                         (cv_if (cv_ispair (cv_snd cv2))
                                            (let
                                               cv3 =
                                                 cv_apply_nummaps_key_option_looku
                                                   (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                   (cv_fst (cv_snd cv2));
                                               cv4 =
                                                 cv_MAP_option_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa;
                                               cv5 = cv_genlist_0_lam___2___1_LENGTH (cv_LENGTH cv4) (cv$Num 0);
                                               cv6 = cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_ZIP (cv$Pair cv5 cv4)));
                                               cv7 = cv_inter (cv_fst (cv_snd cv2)) cv0;
                                               cv8 =
                                                 cv_word_alloc_list_next_var_rename_move cv7
                                                   (cv_add (cv_snd (cv_snd cv2)) (cv$Num 2)) cv1
                                             in
                                               cv_if (cv_ispair cv8)
                                                 (cv_if (cv_ispair (cv_snd cv8))
                                                    (let
                                                       cv9 =
                                                         cv_word_alloc_list_next_var_rename
                                                           (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                           (cv_fst (cv_snd cv8)) (cv_snd (cv_snd cv8))
                                                     in
                                                       cv_if (cv_ispair cv9)
                                                         (cv_if (cv_ispair (cv_snd cv9))
                                                            (let
                                                               cv10 =
                                                                 cv_word_alloc_ssa_cc_trans cv_bits
                                                                   (cv_fst
                                                                      (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                                   (cv_fst (cv_snd cv9)) (cv_snd (cv_snd cv9)) cv_lt
                                                             in
                                                               cv_if (cv_ispair cv10)
                                                                 (cv_if (cv_ispair (cv_snd cv10))
                                                                    (let
                                                                       cv11 =
                                                                         cv_genlist_0_lam___2___1_LENGTH
                                                                           (cv_LENGTH
                                                                              (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))))
                                                                           (cv$Num 0);
                                                                       cv12 =
                                                                         cv$Pair (cv$Num 9)
                                                                           (cv$Pair (cv_fst cv8)
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv_ZIP
                                                                                             (cv$Pair (cv_fst cv9) cv11))))
                                                                                    (cv_fst cv10))))
                                                                     in
                                                                       cv_if
                                                                         (cv_ispair
                                                                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                         (cv_if
                                                                            (cv_ispair
                                                                               (cv_snd
                                                                                  (cv_snd
                                                                                     (cv_snd (cv_snd (cv_snd cv_v))))))
                                                                            (cv_if
                                                                               (cv_ispair
                                                                                  (cv_snd
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_snd (cv_snd cv_v)))))))
                                                                               (cv_if
                                                                                  (cv_ispair
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd cv_v))))))))
                                                                                  (let
                                                                                     cv13 =
                                                                                       cv_word_alloc_next_var_rename
                                                                                         (cv_fst
                                                                                            (cv_snd
                                                                                               (cv_snd
                                                                                                  (cv_snd
                                                                                                     (cv_snd
                                                                                                        (cv_snd cv_v))))))
                                                                                         (cv_fst (cv_snd cv8))
                                                                                         (cv_snd (cv_snd cv10))
                                                                                   in
                                                                                     cv_if (cv_ispair cv13)
                                                                                       (cv_if (cv_ispair (cv_snd cv13))
                                                                                          (let
                                                                                             cv14 =
                                                                                               cv_word_alloc_ssa_cc_trans
                                                                                                 cv_bits
                                                                                                 (cv_fst
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      cv_v)))))))
                                                                                                 (cv_fst (cv_snd cv13))
                                                                                                 (cv_snd (cv_snd cv13))
                                                                                                 cv_lt
                                                                                           in
                                                                                             cv_if (cv_ispair cv14)
                                                                                               (cv_if
                                                                                                  (cv_ispair
                                                                                                     (cv_snd cv14))
                                                                                                  (let
                                                                                                     cv15 =
                                                                                                       cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv_fst cv8)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv_fst
                                                                                                                                 cv13)
                                                                                                                              (cv$Num
                                                                                                                                 2))
                                                                                                                           (cv$Num
                                                                                                                              0))))
                                                                                                                  (cv_fst
                                                                                                                     cv14))));
                                                                                                     cv16 =
                                                                                                       cv_word_alloc_mk_prio
                                                                                                         cv12 cv15;
                                                                                                     cv17 =
                                                                                                       cv_word_alloc_fix_inconsistencies
                                                                                                         cv16
                                                                                                         (cv_fst
                                                                                                            (cv_snd cv10))
                                                                                                         (cv_fst
                                                                                                            (cv_snd cv14))
                                                                                                         (cv_snd
                                                                                                            (cv_snd cv14))
                                                                                                   in
                                                                                                     cv_if
                                                                                                       (cv_ispair cv17)
                                                                                                       (cv_if
                                                                                                          (cv_ispair
                                                                                                             (cv_snd
                                                                                                                cv17))
                                                                                                          (cv_if
                                                                                                             (cv_ispair
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      cv17)))
                                                                                                             (let
                                                                                                                cv18 =
                                                                                                                  cv$Pair
                                                                                                                    (cv$Num
                                                                                                                       9)
                                                                                                                    (cv$Pair
                                                                                                                       cv12
                                                                                                                       (cv_fst
                                                                                                                          cv17));
                                                                                                                cv19 =
                                                                                                                  cv$Pair
                                                                                                                    (cv$Num
                                                                                                                       9)
                                                                                                                    (cv$Pair
                                                                                                                       cv15
                                                                                                                       (cv_fst
                                                                                                                          (cv_snd
                                                                                                                             cv17)));
                                                                                                                cv20 =
                                                                                                                  cv$Pair
                                                                                                                    (cv$Num
                                                                                                                       9)
                                                                                                                    (cv$Pair
                                                                                                                       (cv_fst
                                                                                                                          cv2)
                                                                                                                       (cv$Pair
                                                                                                                          (cv$Num
                                                                                                                             9)
                                                                                                                          (cv$Pair
                                                                                                                             cv6
                                                                                                                             (cv$Pair
                                                                                                                                (cv$Num
                                                                                                                                   8)
                                                                                                                                (cv$Pair
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num
                                                                                                                                         1)
                                                                                                                                      (cv$Pair
                                                                                                                                         cv11
                                                                                                                                         (cv$Pair
                                                                                                                                            cv3
                                                                                                                                            (cv$Pair
                                                                                                                                               cv18
                                                                                                                                               (cv$Pair
                                                                                                                                                  (cv_fst
                                                                                                                                                     (cv_snd
                                                                                                                                                        (cv_snd
                                                                                                                                                           (cv_snd
                                                                                                                                                              (cv_snd
                                                                                                                                                                 (cv_fst
                                                                                                                                                                    (cv_snd
                                                                                                                                                                       cv_v)))))))
                                                                                                                                                  (cv_snd
                                                                                                                                                     (cv_snd
                                                                                                                                                        (cv_snd
                                                                                                                                                           (cv_snd
                                                                                                                                                              (cv_snd
                                                                                                                                                                 (cv_fst
                                                                                                                                                                    (cv_snd
                                                                                                                                                                       cv_v))))))))))))
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv_fst
                                                                                                                                         (cv_snd
                                                                                                                                            (cv_snd
                                                                                                                                               cv_v)))
                                                                                                                                      (cv$Pair
                                                                                                                                         cv5
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num
                                                                                                                                               1)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  2)
                                                                                                                                               (cv$Pair
                                                                                                                                                  cv19
                                                                                                                                                  (cv$Pair
                                                                                                                                                     (cv_fst
                                                                                                                                                        (cv_snd
                                                                                                                                                           (cv_snd
                                                                                                                                                              (cv_snd
                                                                                                                                                                 (cv_snd
                                                                                                                                                                    (cv_snd
                                                                                                                                                                       (cv_snd
                                                                                                                                                                          (cv_snd
                                                                                                                                                                             cv_v))))))))
                                                                                                                                                     (cv_snd
                                                                                                                                                        (cv_snd
                                                                                                                                                           (cv_snd
                                                                                                                                                              (cv_snd
                                                                                                                                                                 (cv_snd
                                                                                                                                                                    (cv_snd
                                                                                                                                                                       (cv_snd
                                                                                                                                                                          (cv_snd
                                                                                                                                                                             cv_v)))))))))))))))))))
                                                                                                              in
                                                                                                                cv$Pair
                                                                                                                  cv20
                                                                                                                  (cv$Pair
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              cv17)))
                                                                                                                     (cv_fst
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              cv17)))))
                                                                                                             (cv$Num 0))
                                                                                                          (cv$Num 0))
                                                                                                       (cv$Num 0))
                                                                                                  (cv$Num 0)) (cv$Num 0))
                                                                                          (cv$Num 0)) (cv$Num 0))
                                                                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                                                         (let
                                                                            cv13 =
                                                                              cv$Pair (cv$Num 9)
                                                                                (cv$Pair (cv_fst cv2)
                                                                                   (cv$Pair (cv$Num 9)
                                                                                      (cv$Pair cv6
                                                                                         (cv$Pair (cv$Num 8)
                                                                                            (cv$Pair
                                                                                               (cv$Pair (cv$Num 1)
                                                                                                  (cv$Pair cv11
                                                                                                     (cv$Pair cv3
                                                                                                        (cv$Pair cv12
                                                                                                           (cv$Pair
                                                                                                              (cv_fst
                                                                                                                 (cv_snd
                                                                                                                    (cv_snd
                                                                                                                       (cv_snd
                                                                                                                          (cv_snd
                                                                                                                             (cv_fst
                                                                                                                                (cv_snd
                                                                                                                                   cv_v)))))))
                                                                                                              (cv_snd
                                                                                                                 (cv_snd
                                                                                                                    (cv_snd
                                                                                                                       (cv_snd
                                                                                                                          (cv_snd
                                                                                                                             (cv_fst
                                                                                                                                (cv_snd
                                                                                                                                   cv_v))))))))))))
                                                                                               (cv$Pair
                                                                                                  (cv_fst
                                                                                                     (cv_snd
                                                                                                        (cv_snd cv_v)))
                                                                                                  (cv$Pair cv5
                                                                                                     (cv$Num 0))))))))
                                                                          in
                                                                            cv$Pair cv13
                                                                              (cv$Pair (cv_fst (cv_snd cv10))
                                                                                 (cv_snd (cv_snd cv10))))) (cv$Num 0))
                                                                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0))
                        (let
                           cv0 = cv_MAP_option_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa;
                           cv1 = cv_genlist_0_lam___2 (cv_LENGTH cv0) (cv$Num 0);
                           cv2 = cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_ZIP (cv$Pair cv1 cv0)));
                           cv3 =
                             cv$Pair (cv$Num 9)
                               (cv$Pair cv2
                                  (cv$Pair (cv$Num 8)
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                           (cv$Pair cv1 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                         in
                           cv$Pair cv3 (cv$Pair cv_ssa cv_na))))
                  (let
                     cv0 = cv_word_alloc_ssa_cc_trans cv_bits (cv_snd cv_v) cv_ssa cv_na cv_lt
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv$Pair (cv$Pair (cv$Num 7) (cv_fst cv0))
                             (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_fst (cv_snd cv_v));
                        cv1 = cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd cv_v))
                      in
                        cv$Pair (cv$Pair (cv$Num 6) (cv$Pair cv0 cv1)) (cv$Pair cv_ssa cv_na))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd cv_v))
                      in
                        cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) cv0)) (cv$Pair cv_ssa cv_na)))
                  (let
                     cv0 = cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd cv_v))))
                             (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd cv_v));
                        cv1 = cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst cv1) cv0))
                                (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_word_alloc_ssa_cc_trans_inst cv_bits (cv_snd cv_v) cv_ssa cv_na
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0))
                          (cv$Num 0)))
                  (let
                     cv0 = cv_map_fst (cv_snd (cv_snd cv_v));
                     cv1 = cv_map_snd (cv_snd (cv_snd cv_v));
                     cv2 = cv_MAP_option_lookup cv1 cv_ssa;
                     cv3 = cv_word_alloc_list_next_var_rename cv0 cv_ssa cv_na
                   in
                     cv_if (cv_ispair cv3)
                       (cv_if (cv_ispair (cv_snd cv3))
                          (let
                             cv4 = cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_ZIP (cv$Pair cv1 (cv_fst cv3))) cv0
                           in
                             cv$Pair
                               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_ZIP (cv$Pair (cv_fst cv3) cv2))))
                               (cv$Pair (cv_word_alloc_force_rename cv4 (cv_fst (cv_snd cv3))) (cv_snd (cv_snd cv3))))
                          (cv$Num 0)) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 18) (cv$Pair cv_ssa cv_na))
         (cv$Pair (cv$Num 0) (cv$Pair cv_ssa cv_na))) -/
def cv_word_alloc_ssa_cc_trans : cv → cv → cv → cv → cv → cv
  | cv_bits, cv_v, cv_ssa, cv_na, cv_lt =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (HOL.cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (HOL.cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (HOL.cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 24) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na;
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (cv.Pair
                      (cv.Pair (cv.Num 25)
                        (cv.Pair (cv_fst cv2)
                          (cv.Pair cv0
                            (cv.Pair cv1
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                      (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv0 := cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 4)) (cv.Num 1)
                    (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 5)) (cv.Num 1)
                      (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 6)) (cv.Num 1)
                        (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 7)))))
                  (cv.Pair
                    (cv.Pair (cv.Num 24)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)))) cv0)))
                    (cv.Pair cv_ssa cv_na))
                  (let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv.Pair (cv.Pair (cv.Num 24) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv1) cv0)))
                        (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                      (cv.Num 0))
                    (cv.Num 0))))
              (let cv0 :=
                cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
              let cv1 := cv_map_fst (cv_toAList cv0);
              let cv2 := cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv.Num 2)) cv1;
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (let cv3 :=
                    cv_apply_nummaps_key_option_looku (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_fst (cv_snd cv2));
                  let cv4 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd cv_v)));
                  let cv5 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                  let cv6 :=
                    cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                  let cv7 :=
                    cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                  let cv8 := cv_inter (cv_fst (cv_snd cv2)) cv0;
                  let cv9 := cv_word_alloc_list_next_var_rename_move cv8 (cv_add (cv_snd (cv_snd cv2)) (cv.Num 2)) cv1;
                  cv_if (cv_ispair cv9)
                    (cv_if (cv_ispair (cv_snd cv9))
                      (let cv10 :=
                        cv.Pair (cv.Num 9)
                          (cv.Pair (cv_fst cv2)
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv.Num 2) cv4)
                                      (cv.Pair (cv.Pair (cv.Num 4) cv5)
                                        (cv.Pair (cv.Pair (cv.Num 6) cv6)
                                          (cv.Pair (cv.Pair (cv.Num 8) cv7) (cv.Num 0)))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 23)
                                      (cv.Pair (cv_fst (cv_snd cv_v))
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) cv3))))))
                                    (cv_fst cv9))))));
                      cv.Pair cv10 (cv.Pair (cv_fst (cv_snd cv9)) (cv_snd (cv_snd cv9))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (HOL.cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 21) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd cv_v));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd cv_v));
                cv.Pair (cv.Pair (cv.Num 22) (cv.Pair cv0 cv1)) (cv.Pair cv_ssa cv_na))
                (let cv0 :=
                  cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
                let cv1 := cv_map_fst (cv_toAList cv0);
                let cv2 := cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv.Num 2)) cv1;
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (let cv3 :=
                      cv_apply_nummaps_key_option_looku (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_fst (cv_snd cv2));
                    let cv4 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv_v));
                    let cv5 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd cv_v)));
                    let cv6 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                    let cv7 :=
                      cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                    let cv8 :=
                      cv_word_alloc_option_lookup (cv_fst (cv_snd cv2))
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                    let cv9 := cv_inter (cv_fst (cv_snd cv2)) cv0;
                    let cv10 :=
                      cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv9 (cv_add (cv_snd (cv_snd cv2)) (cv.Num 2));
                    cv_if (cv_ispair cv10)
                      (cv_if (cv_ispair (cv_snd cv10))
                        (let cv11 :=
                          cv_word_alloc_list_next_var_rename_move (cv_fst (cv_snd cv10)) (cv_snd (cv_snd cv10)) cv1;
                        cv_if (cv_ispair cv11)
                          (cv_if (cv_ispair (cv_snd cv11))
                            (let cv12 :=
                              cv.Pair (cv.Num 9)
                                (cv.Pair (cv_fst cv2)
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 2) cv4)
                                            (cv.Pair (cv.Pair (cv.Num 4) cv5)
                                              (cv.Pair (cv.Pair (cv.Num 6) cv6) (cv.Num 0))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 21)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair cv7 (cv.Pair cv8 cv3))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Pair (cv_fst cv10) (cv.Num 2)) (cv.Num 0))))
                                              (cv_fst cv11))))))));
                            cv.Pair cv12 (cv.Pair (cv_fst (cv_snd cv11)) (cv_snd (cv_snd cv11))))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)))
              (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair (cv.Pair (cv.Num 20) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv_if (HOL.cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 17) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd (cv_snd cv_v)));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair (cv.Pair (cv.Num 19) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv1) cv0)))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                      (let cv1 := cv_word_alloc_ssa_reconcile cv_ssa (cv_fst (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv0)));
                      cv.Pair
                        (cv_if (cv_eq cv1 (cv.Num 0)) (cv.Pair (cv.Num 17) (cv_snd cv_v))
                          (cv.Pair (cv.Num 9) (cv.Pair cv1 (cv.Pair (cv.Num 17) (cv_snd cv_v)))))
                        (cv.Pair cv_ssa cv_na))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Pair (cv.Pair (cv.Num 17) (cv_snd cv_v)) (cv.Pair cv_ssa cv_na))))
              (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                    (let cv1 := cv_word_alloc_ssa_reconcile cv_ssa (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd cv0)));
                    cv.Pair
                      (cv_if (cv_eq cv1 (cv.Num 0)) (cv.Pair (cv.Num 16) (cv_snd cv_v))
                        (cv.Pair (cv.Num 9) (cv.Pair cv1 (cv.Pair (cv.Num 16) (cv_snd cv_v)))))
                      (cv.Pair cv_ssa cv_na))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Pair (cv.Pair (cv.Num 16) (cv_snd cv_v)) (cv.Pair cv_ssa cv_na))))
            (cv_if (HOL.cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 14) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd cv_v));
                let cv1 := cv_MAP_option_lookup (cv_snd (cv_snd cv_v)) cv_ssa;
                let cv2 := cv_genlist_0_lam___2___1_LENGTH (cv_LENGTH cv1) (cv.Num 0);
                let cv3 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_ZIP (cv.Pair cv2 cv1)));
                cv.Pair (cv.Pair (cv.Num 9) (cv.Pair cv3 (cv.Pair (cv.Num 15) (cv.Pair cv0 cv2)))) (cv.Pair cv_ssa cv_na))
                (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_snd cv_v);
                let cv1 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 2) cv0) (cv.Num 0)));
                cv.Pair (cv.Pair (cv.Num 9) (cv.Pair cv1 (cv.Pair (cv.Num 14) (cv.Num 2)))) (cv.Pair cv_ssa cv_na)))
              (let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv2 := cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_ssa cv_na;
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (let cv3 :=
                    cv_word_alloc_next_var_rename (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv2))
                      (cv_snd (cv_snd cv2));
                  cv_if (cv_ispair cv3)
                    (cv_if (cv_ispair (cv_snd cv3))
                      (let cv4 :=
                        cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 4) cv0) (cv.Pair (cv.Pair (cv.Num 6) cv1) (cv.Num 0)))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 13)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 6) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv_fst cv3) (cv.Num 4))
                                      (cv.Pair (cv.Pair (cv_fst cv2) (cv.Num 6)) (cv.Num 0))))))));
                      cv.Pair cv4 (cv.Pair (cv_fst (cv_snd cv3)) (cv_snd (cv_snd cv3))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))))
      else
        if h : c2b (HOL.cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (HOL.cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (HOL.cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 11) (cv_fst cv_v)) then
                let cv0 := cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)));
                let cv1 := cv_map_fst (cv_toAList cv0);
                let cv2 := cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv.Num 2)) cv1;
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (let cv3 := cv_word_alloc_option_lookup (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv_v));
                    let cv4 := cv_apply_nummaps_key_option_looku (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv2));
                    let cv5 := cv_inter (cv_fst (cv_snd cv2)) cv0;
                    let cv6 := cv_word_alloc_list_next_var_rename_move cv5 (cv_add (cv_snd (cv_snd cv2)) (cv.Num 2)) cv1;
                    cv_if (cv_ispair cv6)
                      (cv_if (cv_ispair (cv_snd cv6))
                        (let cv7 :=
                          cv.Pair (cv.Num 9)
                            (cv.Pair (cv_fst cv2)
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 2) cv3) (cv.Num 0))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 2) cv4)) (cv_fst cv6))))));
                        cv.Pair cv7 (cv.Pair (cv_fst (cv_snd cv6)) (cv_snd (cv_snd cv6))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)
              else
                let cv0 := cv_word_alloc_loop_setup (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))) cv_ssa cv_na;
                if h : c2b (cv_ispair cv0) then
                  if h : c2b (cv_ispair (cv_snd cv0)) then
                    let cv1 := cv_apply_nummap_key_option_lookup (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0));
                    let cv2 := cv_apply_nummap_key_option_lookup (cv_snd (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv0));
                    let cv3 := cv_inter (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv_v));
                    let cv4 :=
                      cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd (cv_snd cv_v))) cv3 (cv_snd (cv_snd cv0))
                        (cv.Pair
                          (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v)))))
                          cv_lt);
                    cv_if (cv_ispair cv4)
                      (cv_if (cv_ispair (cv_snd cv4))
                        (let cv5 :=
                          cv_word_alloc_ssa_reconcile (cv_fst (cv_snd cv4)) (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv_v));
                        let cv6 :=
                          cv_if (cv_eq cv5 (cv.Num 0)) (cv_fst cv4) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv4) cv5));
                        cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 11) (cv.Pair cv1 (cv.Pair cv6 cv2)))))
                          (cv.Pair (cv_inter (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd cv4))))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
            else
              let cv0 := cv_word_alloc_option_lookup cv_ssa (cv_fst (cv_snd (cv_snd cv_v)));
              let cv1 :=
                cv_if (HOL.cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv.Num 0)
                      (cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv.Num 0));
              let cv2 :=
                cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_ssa cv_na cv_lt;
              if h : c2b (cv_ispair cv2) then
                if h : c2b (cv_ispair (cv_snd cv2)) then
                  let cv3 :=
                    cv_word_alloc_ssa_cc_trans cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_ssa
                      (cv_snd (cv_snd cv2)) cv_lt;
                  cv_if (cv_ispair cv3)
                    (cv_if (cv_ispair (cv_snd cv3))
                      (let cv4 := cv_word_alloc_mk_prio (cv_fst cv2) (cv_fst cv3);
                      let cv5 :=
                        cv_word_alloc_fix_inconsistencies cv4 (cv_fst (cv_snd cv2)) (cv_fst (cv_snd cv3))
                          (cv_snd (cv_snd cv3));
                      cv_if (cv_ispair cv5)
                        (cv_if (cv_ispair (cv_snd cv5))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv5)))
                            (cv.Pair
                              (cv.Pair (cv.Num 10)
                                (cv.Pair (cv_fst (cv_snd cv_v))
                                  (cv.Pair cv0
                                    (cv.Pair cv1
                                      (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv2) (cv_fst cv5)))
                                        (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv3) (cv_fst (cv_snd cv5)))))))))
                              (cv.Pair (cv_snd (cv_snd (cv_snd cv5))) (cv_fst (cv_snd (cv_snd cv5)))))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
          else
            if h : c2b (HOL.cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 8) (cv_fst cv_v)) then
                let cv0 := cv_word_alloc_ssa_cc_trans cv_bits (cv_fst (cv_snd cv_v)) cv_ssa cv_na cv_lt;
                if h : c2b (cv_ispair cv0) then
                  if h : c2b (cv_ispair (cv_snd cv0)) then
                    let cv1 :=
                      cv_word_alloc_ssa_cc_trans cv_bits (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv0))
                        (cv_snd (cv_snd cv0)) cv_lt;
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                        (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1)))
                          (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          let cv0 :=
                            cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                              (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                          let cv1 := cv_map_fst (cv_toAList cv0);
                          let cv2 := cv_word_alloc_list_next_var_rename_move cv_ssa (cv_add cv_na (cv.Num 2)) cv1;
                          if h : c2b (cv_ispair cv2) then
                            if h : c2b (cv_ispair (cv_snd cv2)) then
                              let cv3 :=
                                cv_apply_nummaps_key_option_looku (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                  (cv_fst (cv_snd cv2));
                              let cv4 := cv_MAP_option_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa;
                              let cv5 := cv_genlist_0_lam___2___1_LENGTH (cv_LENGTH cv4) (cv.Num 0);
                              let cv6 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_ZIP (cv.Pair cv5 cv4)));
                              let cv7 := cv_inter (cv_fst (cv_snd cv2)) cv0;
                              let cv8 :=
                                cv_word_alloc_list_next_var_rename_move cv7 (cv_add (cv_snd (cv_snd cv2)) (cv.Num 2)) cv1;
                              if h : c2b (cv_ispair cv8) then
                                if h : c2b (cv_ispair (cv_snd cv8)) then
                                  let cv9 :=
                                    cv_word_alloc_list_next_var_rename (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                      (cv_fst (cv_snd cv8)) (cv_snd (cv_snd cv8));
                                  if h : c2b (cv_ispair cv9) then
                                    if h : c2b (cv_ispair (cv_snd cv9)) then
                                      let cv10 :=
                                        cv_word_alloc_ssa_cc_trans cv_bits
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_fst (cv_snd cv9))
                                          (cv_snd (cv_snd cv9)) cv_lt;
                                      if h : c2b (cv_ispair cv10) then
                                        if h : c2b (cv_ispair (cv_snd cv10)) then
                                          let cv11 :=
                                            cv_genlist_0_lam___2___1_LENGTH
                                              (cv_LENGTH (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0);
                                          let cv12 :=
                                            cv.Pair (cv.Num 9)
                                              (cv.Pair (cv_fst cv8)
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1) (cv_ZIP (cv.Pair (cv_fst cv9) cv11))))
                                                    (cv_fst cv10))));
                                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                                              if h :
                                                  c2b
                                                    (cv_ispair
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                                if h :
                                                    c2b
                                                      (cv_ispair
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                                                  let cv13 :=
                                                    cv_word_alloc_next_var_rename
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                      (cv_fst (cv_snd cv8)) (cv_snd (cv_snd cv10));
                                                  if h : c2b (cv_ispair cv13) then
                                                    if h : c2b (cv_ispair (cv_snd cv13)) then
                                                      let cv14 :=
                                                        cv_word_alloc_ssa_cc_trans cv_bits
                                                          (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                          (cv_fst (cv_snd cv13)) (cv_snd (cv_snd cv13)) cv_lt;
                                                      cv_if (cv_ispair cv14)
                                                        (cv_if (cv_ispair (cv_snd cv14))
                                                          (let cv15 :=
                                                            cv.Pair (cv.Num 9)
                                                              (cv.Pair (cv_fst cv8)
                                                                (cv.Pair (cv.Num 9)
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Pair (cv_fst cv13) (cv.Num 2))
                                                                          (cv.Num 0))))
                                                                    (cv_fst cv14))));
                                                          let cv16 := cv_word_alloc_mk_prio cv12 cv15;
                                                          let cv17 :=
                                                            cv_word_alloc_fix_inconsistencies cv16 (cv_fst (cv_snd cv10))
                                                              (cv_fst (cv_snd cv14)) (cv_snd (cv_snd cv14));
                                                          cv_if (cv_ispair cv17)
                                                            (cv_if (cv_ispair (cv_snd cv17))
                                                              (cv_if (cv_ispair (cv_snd (cv_snd cv17)))
                                                                (let cv18 :=
                                                                  cv.Pair (cv.Num 9) (cv.Pair cv12 (cv_fst cv17));
                                                                let cv19 :=
                                                                  cv.Pair (cv.Num 9)
                                                                    (cv.Pair cv15 (cv_fst (cv_snd cv17)));
                                                                let cv20 :=
                                                                  cv.Pair (cv.Num 9)
                                                                    (cv.Pair (cv_fst cv2)
                                                                      (cv.Pair (cv.Num 9)
                                                                        (cv.Pair cv6
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair cv11
                                                                                  (cv.Pair cv3
                                                                                    (cv.Pair cv18
                                                                                      (cv.Pair
                                                                                        (cv_fst
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_fst
                                                                                                    (cv_snd cv_v)))))))
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_fst
                                                                                                    (cv_snd
                                                                                                      cv_v))))))))))))
                                                                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                                                (cv.Pair cv5
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair cv19
                                                                                        (cv.Pair
                                                                                          (cv_fst
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          cv_v))))))))
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          cv_v)))))))))))))))))));
                                                                cv.Pair cv20
                                                                  (cv.Pair (cv_snd (cv_snd (cv_snd cv17)))
                                                                    (cv_fst (cv_snd (cv_snd cv17)))))
                                                                (cv.Num 0))
                                                              (cv.Num 0))
                                                            (cv.Num 0))
                                                          (cv.Num 0))
                                                        (cv.Num 0)
                                                    else cv.Num 0
                                                  else cv.Num 0
                                                else cv.Num 0
                                              else cv.Num 0
                                            else cv.Num 0
                                          else
                                            let cv13 :=
                                              cv.Pair (cv.Num 9)
                                                (cv.Pair (cv_fst cv2)
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair cv6
                                                      (cv.Pair (cv.Num 8)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair cv11
                                                              (cv.Pair cv3
                                                                (cv.Pair cv12
                                                                  (cv.Pair
                                                                    (cv_fst
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                            (cv.Pair cv5 (cv.Num 0))))))));
                                            cv.Pair cv13 (cv.Pair (cv_fst (cv_snd cv10)) (cv_snd (cv_snd cv10)))
                                        else cv.Num 0
                                      else cv.Num 0
                                    else cv.Num 0
                                  else cv.Num 0
                                else cv.Num 0
                              else cv.Num 0
                            else cv.Num 0
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else
                  let cv0 := cv_MAP_option_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_ssa;
                  let cv1 := cv_genlist_0_lam___2 (cv_LENGTH cv0) (cv.Num 0);
                  let cv2 := cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_ZIP (cv.Pair cv1 cv0)));
                  let cv3 :=
                    cv.Pair (cv.Num 9)
                      (cv.Pair cv2
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv.Pair cv1 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))));
                  cv.Pair cv3 (cv.Pair cv_ssa cv_na)
            else
              let cv0 := cv_word_alloc_ssa_cc_trans cv_bits (cv_snd cv_v) cv_ssa cv_na cv_lt;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair (cv.Pair (cv.Num 7) (cv_fst cv0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (cv.Num 0))
                (cv.Num 0)
        else
          cv_if (HOL.cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 5) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_fst (cv_snd cv_v));
                let cv1 := cv_word_alloc_option_lookup cv_ssa (cv_snd (cv_snd cv_v));
                cv.Pair (cv.Pair (cv.Num 6) (cv.Pair cv0 cv1)) (cv.Pair cv_ssa cv_na))
                (let cv0 := cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd cv_v));
                cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) cv0)) (cv.Pair cv_ssa cv_na)))
              (let cv0 := cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (HOL.cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 2) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_ssa_cc_trans_exp cv_ssa (cv_snd (cv_snd cv_v));
                let cv1 := cv_word_alloc_next_var_rename (cv_fst (cv_snd cv_v)) cv_ssa cv_na;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst cv1) cv0))
                      (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv0 := cv_word_alloc_ssa_cc_trans_inst cv_bits (cv_snd cv_v) cv_ssa cv_na;
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv.Num 0))
                  (cv.Num 0)))
              (let cv0 := cv_map_fst (cv_snd (cv_snd cv_v));
              let cv1 := cv_map_snd (cv_snd (cv_snd cv_v));
              let cv2 := cv_MAP_option_lookup cv1 cv_ssa;
              let cv3 := cv_word_alloc_list_next_var_rename cv0 cv_ssa cv_na;
              cv_if (cv_ispair cv3)
                (cv_if (cv_ispair (cv_snd cv3))
                  (let cv4 := cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_ZIP (cv.Pair cv1 (cv_fst cv3))) cv0;
                  cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_ZIP (cv.Pair (cv_fst cv3) cv2))))
                    (cv.Pair (cv_word_alloc_force_rename cv4 (cv_fst (cv_snd cv3))) (cv_snd (cv_snd cv3))))
                  (cv.Num 0))
                (cv.Num 0)))
    else
      cv_if (HOL.cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 18) (cv.Pair cv_ssa cv_na))
        (cv.Pair (cv.Num 0) (cv.Pair cv_ssa cv_na))
  termination_by _ v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_n cv_lim cv_prog.
    cv_word_alloc_setup_ssa cv_bits cv_n cv_lim cv_prog =
    (let
       cv0 = cv_word_alloc_even_list cv_n;
       cv1 = cv_word_alloc_list_next_var_rename cv0 (cv$Num 0) cv_lim
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_ispair (cv_snd cv1))
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_ZIP (cv$Pair (cv_fst cv1) cv0))))
               (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_alloc_setup_ssa (cv_bits : cv) (cv_n : cv) (cv_lim : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_word_alloc_even_list cv_n;
  let cv1 := cv_word_alloc_list_next_var_rename cv0 (cv.Num 0) cv_lim;
  cv_if (cv_ispair cv1)
    (cv_if (cv_ispair (cv_snd cv1))
      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_ZIP (cv.Pair (cv_fst cv1) cv0))))
        (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_v cv_live.
    cv_word_alloc_get_live_inst cv_bits cv_v cv_live =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) cv_live
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) cv_live)
                           (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) cv_live)))
                        (cv_if (cv_eq cv_bits (cv$Num 64)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)
                           (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))))) cv_live)
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) cv_live
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) cv_live
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)
                        (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv_live)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_live (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv_live)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_live (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                              (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))))
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                              (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
                     (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                 (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
                        (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                              (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
                     (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                              (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                 (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))) (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                              (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                 (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                    (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))) (cv$Num 0)))
                        (cv$Num 0))))) (cv_delete (cv_fst (cv_snd cv_v)) cv_live))) cv_live -/
def cv_word_alloc_get_live_inst (cv_bits : cv) (cv_v : cv) (cv_live : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) cv_live
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0) cv_live)
                  (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                    (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0) cv_live)))
                (cv_if (cv_eq cv_bits (cv.Num 64)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live)))))
            cv_live)
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) cv_live
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) cv_live
                (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv_live))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_live (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv_live))
              (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_live (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
              (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))))
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                    (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
              (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                    (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                      (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
                (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))
              (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                      (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live)))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                      (cv_insert (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                        (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live)))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (cv_delete (cv_fst (cv_snd cv_v)) cv_live)))
    cv_live

/- HOL4: ∀cv_v cv_lt cv_live cv_bits.
    cv_word_alloc_get_live cv_bits cv_v cv_live cv_lt =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_delete (cv_fst (cv_snd cv_v)) cv_live)))
                     (let
                        cv0 = cv_word_alloc_get_live_exp (cv_snd (cv_snd (cv_snd cv_v)))
                      in
                        cv_if
                          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 4)) (cv$Num 1)
                             (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 5)) (cv$Num 1)
                                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 6)) (cv$Num 1)
                                   (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 7)))))
                          (cv_union cv0 (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv_live))
                          (cv_union cv0 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
                  (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                              (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv_list_insert (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0)))
                        cv_live)
                     (cv_list_insert
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
                        (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv_delete (cv_fst (cv_snd cv_v)) cv_live)))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0)
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                     (let
                        cv0 = cv_oEL (cv_snd cv_v) cv_lt
                      in
                        cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_fst (cv_snd cv0)) (cv$Num 0))
                          (cv$Num 0)))
                  (let
                     cv0 = cv_oEL (cv_snd cv_v) cv_lt
                   in
                     cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_snd (cv_snd cv0)) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv_insert (cv_fst (cv_snd cv_v)) (cv$Num 0)
                        (cv_word_alloc_numset_list_insert (cv_snd (cv_snd cv_v)) cv_live))
                     (cv_insert (cv_snd cv_v) (cv$Num 0) cv_live))
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                     (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_delete (cv_fst (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live)))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv_insert (cv_fst (cv_snd cv_v)) (cv$Num 0)
                        (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv_fst (cv_snd cv_v)))
                  (let
                     cv0 =
                       cv_word_alloc_get_live cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_lt;
                     cv1 =
                       cv_word_alloc_get_live cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_lt;
                     cv2 = cv_union cv0 cv1
                   in
                     cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                       (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv2)
                       (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_insert (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                             (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv2)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_word_alloc_get_live cv_bits (cv_fst (cv_snd cv_v))
                        (cv_word_alloc_get_live cv_bits (cv_snd (cv_snd cv_v)) cv_live cv_lt) cv_lt)
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_union
                                 (cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                 (cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
                              (cv$Num 0)) (cv$Num 0))
                        (cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
                  (cv_word_alloc_get_live cv_bits (cv_snd cv_v) cv_live cv_lt)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv_insert (cv_snd (cv_snd cv_v)) (cv$Num 0)
                        (cv_union (cv_word_alloc_get_live_exp (cv_fst (cv_snd cv_v))) cv_live))
                     (cv_union (cv_word_alloc_get_live_exp (cv_snd (cv_snd cv_v))) cv_live))
                  (cv_delete (cv_fst (cv_snd cv_v)) cv_live))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_get_live_exp (cv_snd (cv_snd cv_v))
                      in
                        cv_union cv0 (cv_delete (cv_fst (cv_snd cv_v)) cv_live))
                     (cv_word_alloc_get_live_inst cv_bits (cv_snd cv_v) cv_live))
                  (let
                     cv0 = cv_FOLDR_delete_MAP_FST (cv_map_fst (cv_snd (cv_snd cv_v))) cv_live
                   in
                     cv_word_alloc_numset_list_insert (cv_map_snd (cv_snd (cv_snd cv_v))) cv0))))) cv_live -/
def cv_word_alloc_get_live : cv → cv → cv → cv → cv
  | cv_bits, cv_v, cv_live, cv_lt =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (HOL.cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (HOL.cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (HOL.cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                    (cv_delete (cv_fst (cv_snd cv_v)) cv_live)))
                (let cv0 := cv_word_alloc_get_live_exp (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 4)) (cv.Num 1)
                    (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 5)) (cv.Num 1)
                      (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 6)) (cv.Num 1)
                        (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 7)))))
                  (cv_union cv0 (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv_live))
                  (cv_union cv0 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))
              (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                      (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
            (cv_if (HOL.cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv_list_insert (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))) cv_live)
                (cv_list_insert
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))))))
                  (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
              (cv_delete (cv_fst (cv_snd cv_v)) cv_live)))
          (cv_if (HOL.cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
                cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_fst (cv_snd cv0)) (cv.Num 0)) (cv.Num 0)))
              (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
              cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_snd (cv_snd cv0)) (cv.Num 0)) (cv.Num 0)))
            (cv_if (HOL.cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv_insert (cv_fst (cv_snd cv_v)) (cv.Num 0)
                  (cv_word_alloc_numset_list_insert (cv_snd (cv_snd cv_v)) cv_live))
                (cv_insert (cv_snd cv_v) (cv.Num 0) cv_live))
              (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_delete (cv_fst (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))))))
      else
        if h : c2b (HOL.cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (HOL.cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (HOL.cv_lt (cv.Num 10) (cv_fst cv_v)) then
              cv_if (HOL.cv_lt (cv.Num 11) (cv_fst cv_v))
                (cv_insert (cv_fst (cv_snd cv_v)) (cv.Num 0)
                  (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_fst (cv_snd cv_v))
            else
              let cv0 := cv_word_alloc_get_live cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_lt;
              let cv1 := cv_word_alloc_get_live cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_lt;
              let cv2 := cv_union cv0 cv1;
              cv_if (HOL.cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv2)
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_insert (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv2))
                  (cv.Num 0))
          else
            if h : c2b (HOL.cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv_word_alloc_get_live cv_bits (cv_fst (cv_snd cv_v))
                  (cv_word_alloc_get_live cv_bits (cv_snd (cv_snd cv_v)) cv_live cv_lt) cv_lt
              else
                cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                      (cv_union
                        (cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                        (cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
            else cv_word_alloc_get_live cv_bits (cv_snd cv_v) cv_live cv_lt
        else
          cv_if (HOL.cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv_insert (cv_snd (cv_snd cv_v)) (cv.Num 0)
                  (cv_union (cv_word_alloc_get_live_exp (cv_fst (cv_snd cv_v))) cv_live))
                (cv_union (cv_word_alloc_get_live_exp (cv_snd (cv_snd cv_v))) cv_live))
              (cv_delete (cv_fst (cv_snd cv_v)) cv_live))
            (cv_if (HOL.cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 2) (cv_fst cv_v))
                (let cv0 := cv_word_alloc_get_live_exp (cv_snd (cv_snd cv_v));
                cv_union cv0 (cv_delete (cv_fst (cv_snd cv_v)) cv_live))
                (cv_word_alloc_get_live_inst cv_bits (cv_snd cv_v) cv_live))
              (let cv0 := cv_FOLDR_delete_MAP_FST (cv_map_fst (cv_snd (cv_snd cv_v))) cv_live;
              cv_word_alloc_numset_list_insert (cv_map_snd (cv_snd (cv_snd cv_v))) cv0))
    else cv_live
  termination_by _ v _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_v cv_live.
    cv_word_alloc_remove_dead_inst cv_bits cv_v cv_live =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                           (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                              (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv$Num 0)) (cv$Num 0)))))
                  (cv$Num 0))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0)) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                           (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                           (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv$Num 0))
                           (cv$Num 0)))
                     (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                        (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv$Num 0))
                        (cv$Num 0)))
                  (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                     (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                        (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv$Num 0)) (cv$Num 0))
                     (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv$Num 0)) (cv$Num 0)))))
            (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv$Num 0)))) (cv$Num 1) -/
def cv_word_alloc_remove_dead_inst (cv_bits : cv) (cv_v : cv) (cv_live : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                  (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                    (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv.Num 0)) (cv.Num 0)))))
            (cv.Num 0))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0)) (cv.Num 0))
              (cv.Num 0))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                  (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv.Num 0)) (cv.Num 0))
                (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                  (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv.Num 0)) (cv.Num 0)))
              (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv.Num 0)) (cv.Num 0)))
            (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
              (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live) (cv.Num 0)) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv.Num 0)) (cv.Num 0))
              (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv.Num 0))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_live) (cv.Num 0)) (cv.Num 0)))))
        (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv.Num 0))))
    (cv.Num 1)

/- HOL4: ∀cv_v cv_nlive cv_lt cv_live cv_bits.
    cv_word_alloc_remove_dead cv_bits cv_v cv_live cv_nlive cv_lt =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (let
                        cv0 =
                          cv$Pair (cv$Num 25)
                            (cv$Pair (cv_fst (cv_snd cv_v))
                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      in
                        cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                     (cv$Pair
                        (cv$Pair (cv$Num 24)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Pair
                           (cv_word_alloc_get_live cv_bits
                              (cv$Pair (cv$Num 24)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) cv_live
                              cv_lt) cv_nlive)))
                  (cv$Pair
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                     (cv$Pair
                        (cv_word_alloc_get_live cv_bits
                           (cv$Pair (cv$Num 23)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) cv_live
                           cv_lt) cv_nlive)))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv_word_alloc_get_live cv_bits
                              (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live
                              cv_lt) cv_nlive))
                     (cv$Pair
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                        (cv$Pair
                           (cv_word_alloc_get_live cv_bits
                              (cv$Pair (cv$Num 21)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) cv_live
                              cv_lt) cv_nlive)))
                  (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                     (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv_delete (cv_fst (cv_snd cv_v)) cv_live) cv_nlive)))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv$Num 0))
                        (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                        (cv$Pair
                           (cv$Pair (cv$Num 19)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv$Pair
                              (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0)
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                              (cv_FILTER_lam____ cv_nlive (cv$Num 6)))))
                     (let
                        cv0 = cv$Pair (cv$Num 17) (cv_snd cv_v)
                      in
                        cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0))))
                  (let
                     cv0 = cv$Pair (cv$Num 16) (cv_snd cv_v)
                   in
                     cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (let
                        cv0 = cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                      in
                        cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                     (let
                        cv0 = cv$Pair (cv$Num 14) (cv_snd cv_v)
                      in
                        cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0))))
                  (cv$Pair
                     (cv$Pair (cv$Num 13)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv$Pair
                        (cv_word_alloc_get_live cv_bits
                           (cv$Pair (cv$Num 13)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) cv_live cv_lt) cv_nlive)))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (let
                        cv0 = cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                      in
                        cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                     (let
                        cv0 = cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v)))) cv_lt;
                        cv1 =
                          cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v))
                            (cv$Num 0) cv0
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv$Pair
                                (cv$Pair (cv$Num 11)
                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv_fst cv1) (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
                  (let
                     cv0 =
                       cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live
                         cv_nlive cv_lt
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (let
                             cv1 =
                               cv_word_alloc_remove_dead cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 cv_live cv_nlive cv_lt
                           in
                             cv_if (cv_ispair cv1)
                               (cv_if (cv_ispair (cv_snd cv1))
                                  (let
                                     cv2 = cv_union (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1));
                                     cv3 =
                                       cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                         (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv2)
                                         (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                            (cv_insert (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                               (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv2)) (cv$Num 0));
                                     cv4 = cv_FILTER_lam_IN_LIST_TO_SET (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1));
                                     cv5 =
                                       cv_if
                                         (cv_if (cv_eq (cv_fst cv0) (cv$Num 0)) (cv_eq (cv_fst cv1) (cv$Num 0))
                                            (cv$Num 0)) (cv$Num 0)
                                         (cv$Pair (cv$Num 10)
                                            (cv$Pair (cv_fst (cv_snd cv_v))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                     (cv$Pair (cv_fst cv0) (cv_fst cv1))))))
                                   in
                                     cv$Pair cv5 (cv$Pair cv3 cv4)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_alloc_remove_dead cv_bits (cv_snd (cv_snd cv_v)) cv_live cv_nlive cv_lt
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (let
                                cv1 =
                                  cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0))
                                    (cv_snd (cv_snd cv0)) cv_lt
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_if (cv_ispair (cv_snd cv1))
                                     (let
                                        cv2 =
                                          cv_if (cv_eq (cv_fst cv1) (cv$Num 0)) (cv_fst cv0)
                                            (cv_if (cv_eq (cv_fst cv0) (cv$Num 0)) (cv_fst cv1)
                                               (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv1) (cv_fst cv0))))
                                      in
                                        cv$Pair cv2 (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (let
                                       cv0 =
                                         cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                           (cv$Num 0);
                                       cv1 =
                                         cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                           (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                                       cv2 = cv_union cv1 cv0;
                                       cv3 =
                                         cv_word_alloc_remove_dead cv_bits
                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_live cv_nlive
                                           cv_lt
                                     in
                                       cv_if (cv_ispair cv3)
                                         (let
                                            cv4 =
                                              cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                   (cv_if
                                                      (cv_ispair
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                      (cv_if
                                                         (cv_ispair
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair
                                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                               (cv$Pair
                                                                  (cv_fst
                                                                     (cv_word_alloc_remove_dead cv_bits
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                                        cv_live cv_nlive cv_lt))
                                                                  (cv$Pair
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)
                                          in
                                            cv$Pair
                                              (cv$Pair (cv$Num 8)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 1)
                                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                             (cv$Pair (cv_fst cv3)
                                                                (cv$Pair
                                                                   (cv_fst
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                                   (cv_snd
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv4))))
                                              (cv$Pair cv2 (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0))
                        (let
                           cv0 =
                             cv$Pair (cv$Num 8)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                         in
                           cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))))
                  (let
                     cv0 = cv_word_alloc_remove_dead cv_bits (cv_snd cv_v) cv_live cv_nlive cv_lt
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv$Pair (cv$Pair (cv$Num 7) (cv_fst cv0))
                             (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv_word_alloc_get_live cv_bits
                              (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live cv_lt)
                           cv_nlive))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                              (let
                                 cv0 = cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                               in
                                 cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                              (cv_if (cv_list_mem (cv_fst (cv_snd cv_v)) cv_nlive)
                                 (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd cv_v))
                                          (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv$Pair (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) cv_live)
                                       (cv$Pair (cv_fst (cv_snd cv_v)) cv_nlive)))))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (let
                                 cv0 = cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                               in
                                 cv$Pair cv0 (cv$Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv$Num 0)))
                              (cv$Num 0)))))
                  (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                     (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv_delete (cv_fst (cv_snd cv_v)) cv_live)
                           (cv_FILTER_lam____ cv_nlive (cv_snd (cv_snd cv_v)))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv_word_alloc_get_live cv_bits
                              (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live cv_lt)
                           cv_nlive))
                     (cv_if (cv_word_alloc_remove_dead_inst cv_bits (cv_snd cv_v) cv_live)
                        (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv_snd cv_v))
                           (cv$Pair (cv_word_alloc_get_live_inst cv_bits (cv_snd cv_v) cv_live) cv_nlive))))
                  (let
                     cv0 = cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd (cv_snd cv_v)) cv_live
                   in
                     cv_if (cv_eq cv0 (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair cv_live cv_nlive))
                       (let
                          cv1 = cv_FOLDR_delete_MAP_FST (cv_map_fst cv0) cv_live
                        in
                          cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) cv0))
                            (cv$Pair (cv_word_alloc_numset_list_insert (cv_map_snd cv0) cv1) cv_nlive)))))))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv$Pair (cv$Num 18) (cv$Pair (cv_word_alloc_get_live cv_bits (cv$Num 18) cv_live cv_lt) cv_nlive))
         (cv$Pair (cv$Num 0) (cv$Pair (cv_word_alloc_get_live cv_bits (cv$Num 0) cv_live cv_lt) cv_nlive))) -/
def cv_word_alloc_remove_dead : cv → cv → cv → cv → cv → cv
  | cv_bits, cv_v, cv_live, cv_nlive, cv_lt =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (HOL.cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (HOL.cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (HOL.cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 24) (cv_fst cv_v))
                (let cv0 :=
                  cv.Pair (cv.Num 25)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))));
                cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0)))
                (cv.Pair
                  (cv.Pair (cv.Num 24)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair
                    (cv_word_alloc_get_live cv_bits
                      (cv.Pair (cv.Num 24)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                      cv_live cv_lt)
                    cv_nlive)))
              (cv.Pair
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                (cv.Pair
                  (cv_word_alloc_get_live cv_bits
                    (cv.Pair (cv.Num 23)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                    cv_live cv_lt)
                  cv_nlive)))
            (cv_if (HOL.cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv.Pair
                    (cv_word_alloc_get_live cv_bits
                      (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live cv_lt)
                    cv_nlive))
                (cv.Pair
                  (cv.Pair (cv.Num 21)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                  (cv.Pair
                    (cv_word_alloc_get_live cv_bits
                      (cv.Pair (cv.Num 21)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                      cv_live cv_lt)
                    cv_nlive)))
              (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                (cv.Pair (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_delete (cv_fst (cv_snd cv_v)) cv_live) cv_nlive)))))
          (cv_if (HOL.cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_live) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                  (cv.Pair
                    (cv.Pair (cv.Num 19)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Pair
                      (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_live))
                      (cv_FILTER_lam____ cv_nlive (cv.Num 6)))))
                (let cv0 := cv.Pair (cv.Num 17) (cv_snd cv_v);
                cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0))))
              (let cv0 := cv.Pair (cv.Num 16) (cv_snd cv_v);
              cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0))))
            (cv_if (HOL.cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 14) (cv_fst cv_v))
                (let cv0 := cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
                cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0)))
                (let cv0 := cv.Pair (cv.Num 14) (cv_snd cv_v);
                cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0))))
              (cv.Pair
                (cv.Pair (cv.Num 13)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv.Pair
                  (cv_word_alloc_get_live cv_bits
                    (cv.Pair (cv.Num 13)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                    cv_live cv_lt)
                  cv_nlive))))
      else
        if h : c2b (HOL.cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (HOL.cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (HOL.cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 11) (cv_fst cv_v)) then
                let cv0 := cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
                cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0))
              else
                let cv0 := cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v)))) cv_lt;
                let cv1 :=
                  cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)) (cv.Num 0) cv0;
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 11)
                        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv1) (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))
                    (cv.Num 0))
                  (cv.Num 0)
            else
              let cv0 :=
                cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_nlive
                  cv_lt;
              if h : c2b (cv_ispair cv0) then
                if h : c2b (cv_ispair (cv_snd cv0)) then
                  let cv1 :=
                    cv_word_alloc_remove_dead cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_live cv_nlive
                      cv_lt;
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (let cv2 := cv_union (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1));
                      let cv3 :=
                        cv_if (HOL.cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv2)
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_insert (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                              (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv2))
                            (cv.Num 0));
                      let cv4 := cv_FILTER_lam_IN_LIST_TO_SET (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1));
                      let cv5 :=
                        cv_if (cv_if (cv_eq (cv_fst cv0) (cv.Num 0)) (cv_eq (cv_fst cv1) (cv.Num 0)) (cv.Num 0))
                          (cv.Num 0)
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv_fst cv0) (cv_fst cv1))))));
                      cv.Pair cv5 (cv.Pair cv3 cv4))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
          else
            if h : c2b (HOL.cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 8) (cv_fst cv_v)) then
                let cv0 := cv_word_alloc_remove_dead cv_bits (cv_snd (cv_snd cv_v)) cv_live cv_nlive cv_lt;
                if h : c2b (cv_ispair cv0) then
                  if h : c2b (cv_ispair (cv_snd cv0)) then
                    let cv1 :=
                      cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))
                        cv_lt;
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                        (let cv2 :=
                          cv_if (cv_eq (cv_fst cv1) (cv.Num 0)) (cv_fst cv0)
                            (cv_if (cv_eq (cv_fst cv0) (cv.Num 0)) (cv_fst cv1)
                              (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv1) (cv_fst cv0))));
                        cv.Pair cv2 (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          let cv0 := cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0);
                          let cv1 :=
                            cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                              (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                          let cv2 := cv_union cv1 cv0;
                          let cv3 :=
                            cv_word_alloc_remove_dead cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                              cv_live cv_nlive cv_lt;
                          if h : c2b (cv_ispair cv3) then
                            let cv4 :=
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                    if h :
                                        c2b
                                          (cv_ispair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                                      cv.Pair (cv.Num 1)
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv.Pair
                                            (cv_fst
                                              (cv_word_alloc_remove_dead cv_bits
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                cv_live cv_nlive cv_lt))
                                            (cv.Pair
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                    else cv.Num 0
                                  else cv.Num 0
                                else cv.Num 0
                              else cv.Num 0;
                            cv.Pair
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                        (cv.Pair (cv_fst cv3)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv4))))
                              (cv.Pair cv2 (cv.Num 0))
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else
                  let cv0 :=
                    cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
                  cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0))
            else
              let cv0 := cv_word_alloc_remove_dead cv_bits (cv_snd cv_v) cv_live cv_nlive cv_lt;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair (cv.Pair (cv.Num 7) (cv_fst cv0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (cv.Num 0))
                (cv.Num 0)
        else
          cv_if (HOL.cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv.Pair
                    (cv_word_alloc_get_live cv_bits
                      (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live cv_lt)
                    cv_nlive))
                (cv_if (HOL.cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                  (let cv0 := cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
                  cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0)))
                  (cv_if (HOL.cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (HOL.cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                      (let cv0 := cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
                      cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0)))
                      (cv_if (cv_list_mem (cv_fst (cv_snd cv_v)) cv_nlive) (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Pair (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0) cv_live)
                            (cv.Pair (cv_fst (cv_snd cv_v)) cv_nlive)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (let cv0 := cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
                      cv.Pair cv0 (cv.Pair (cv_word_alloc_get_live cv_bits cv0 cv_live cv_lt) (cv.Num 0)))
                      (cv.Num 0)))))
              (cv_if (cv_eq (cv_lookup (cv_fst (cv_snd cv_v)) cv_live) (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_delete (cv_fst (cv_snd cv_v)) cv_live)
                    (cv_FILTER_lam____ cv_nlive (cv_snd (cv_snd cv_v)))))))
            (cv_if (HOL.cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv.Pair
                    (cv_word_alloc_get_live cv_bits
                      (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_live cv_lt)
                    cv_nlive))
                (cv_if (cv_word_alloc_remove_dead_inst cv_bits (cv_snd cv_v) cv_live)
                  (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_snd cv_v))
                    (cv.Pair (cv_word_alloc_get_live_inst cv_bits (cv_snd cv_v) cv_live) cv_nlive))))
              (let cv0 := cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd (cv_snd cv_v)) cv_live;
              cv_if (cv_eq cv0 (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Pair cv_live cv_nlive))
                (let cv1 := cv_FOLDR_delete_MAP_FST (cv_map_fst cv0) cv_live;
                cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) cv0))
                  (cv.Pair (cv_word_alloc_numset_list_insert (cv_map_snd cv0) cv1) cv_nlive))))
    else
      cv_if (HOL.cv_lt (cv.Num 0) cv_v)
        (cv.Pair (cv.Num 18) (cv.Pair (cv_word_alloc_get_live cv_bits (cv.Num 18) cv_live cv_lt) cv_nlive))
        (cv.Pair (cv.Num 0) (cv.Pair (cv_word_alloc_get_live cv_bits (cv.Num 0) cv_live cv_lt) cv_nlive))
  termination_by _ v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_prog.
    cv_word_alloc_remove_dead_prog cv_bits cv_prog =
    cv_fst (cv_word_alloc_remove_dead cv_bits cv_prog (cv$Num 0) (cv$Num 0) (cv$Num 0)) -/
def cv_word_alloc_remove_dead_prog (cv_bits : cv) (cv_prog : cv) : cv :=
  cv_fst (cv_word_alloc_remove_dead cv_bits cv_prog (cv.Num 0) (cv.Num 0) (cv.Num 0))

/- HOL4: (∀cv_v cv_colour.
     cv_backend_cv_apply_colour_exp' cv_colour cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_backend_cv_apply_colour_exp' cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_backend_cv_apply_colour_exp'_list cv_colour (cv_snd (cv_snd cv_v))))))
          (cv$Pair (cv$Num 3) (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd cv_v))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv_snd cv_v))
             (cv$Pair (cv$Num 1) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))))
          (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)))) ∧
  ∀cv_v cv_f.
    cv_backend_cv_apply_colour_exp'_list cv_f cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_backend_cv_apply_colour_exp' cv_f (cv_fst cv_v))
         (cv_backend_cv_apply_colour_exp'_list cv_f (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_backend_cv_apply_colour_exp' (cv_colour : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_backend_cv_apply_colour_exp' cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv_backend_cv_apply_colour_exp'_list cv_colour (cv_snd (cv_snd cv_v))))))
      (cv.Pair (cv.Num 3) (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd cv_v))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v))
        (cv.Pair (cv.Num 1) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))))
      (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)))
def cv_backend_cv_apply_colour_exp'_list (cv_f : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_backend_cv_apply_colour_exp' cv_f (cv_fst cv_v))
      (cv_backend_cv_apply_colour_exp'_list cv_f (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_colour cv_v.
    cv_backend_cv_apply_colour_imm' cv_colour cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))) (cv$Num 0)) -/
def cv_backend_cv_apply_colour_imm' (cv_colour : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv_colour cv_v.
    cv_backend_cv_apply_colour_inst' cv_colour cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 15)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 14)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 13)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 12)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 11)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv$Pair
                                          (cv_word_alloc_total_colour cv_colour
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                          (cv_word_alloc_total_colour cv_colour
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_backend_cv_apply_colour_imm' cv_colour
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_backend_cv_apply_colour_imm' cv_colour
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 0)))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))))
      (cv$Num 0) -/
def cv_backend_cv_apply_colour_inst' (cv_colour : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 13)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 12)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Pair
                            (cv_word_alloc_total_colour cv_colour
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv_word_alloc_total_colour cv_colour
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_backend_cv_apply_colour_imm' cv_colour
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_backend_cv_apply_colour_imm' cv_colour
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                (cv.Num 0)))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_colour.
    cv_backend_cv_apply_colour' cv_colour cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair (cv$Num 25)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv$Pair (cv$Num 24)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv$Num 23)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair
                                 (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                    (cv_apply_nummaps_key' cv_colour
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Num 22)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 21)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair
                                    (cv_word_alloc_total_colour cv_colour
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv$Pair
                                       (cv_word_alloc_total_colour cv_colour
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                       (cv_apply_nummaps_key' cv_colour
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                  (cv$Pair (cv$Num 20)
                     (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv$Pair (cv$Num 19)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv$Pair (cv$Num 17) (cv_snd cv_v))) (cv$Pair (cv$Num 16) (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair (cv$Num 15)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_MAP_total_colour (cv_snd (cv_snd cv_v)) cv_colour)))
                     (cv$Pair (cv$Num 14) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))))
                  (cv$Pair (cv$Num 13)
                     (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair
                                 (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv$Pair (cv$Num 12)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_apply_nummaps_key' cv_colour (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv_apply_nummap_key' cv_colour (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv_backend_cv_apply_colour' cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_apply_nummap_key' cv_colour (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_backend_cv_apply_colour_imm' cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair
                                 (cv_backend_cv_apply_colour' cv_colour
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_backend_cv_apply_colour' cv_colour
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv_backend_cv_apply_colour' cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_backend_cv_apply_colour' cv_colour (cv_snd (cv_snd cv_v)))))
                     (let
                        cv0 =
                          cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair
                                              (cv_MAP_total_colour (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_colour)
                                              (cv$Pair
                                                 (cv_apply_nummaps_key' cv_colour
                                                    (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                 (cv$Pair
                                                    (cv_backend_cv_apply_colour' cv_colour
                                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                    (cv$Pair
                                                       (cv_fst
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0);
                        cv1 = cv_MAP_total_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_colour;
                        cv2 =
                          cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair
                                           (cv_word_alloc_total_colour cv_colour
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                           (cv$Pair
                                              (cv_backend_cv_apply_colour' cv_colour
                                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                              (cv$Pair
                                                 (cv_fst
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                 (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)
                      in
                        cv$Pair (cv$Num 8) (cv$Pair cv0 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair cv1 cv2)))))
                  (cv$Pair (cv$Num 7) (cv_backend_cv_apply_colour' cv_colour (cv_snd cv_v)))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv_backend_cv_apply_colour_exp' cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd cv_v))))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                           (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 2) (cv_backend_cv_apply_colour_inst' cv_colour (cv_snd cv_v))))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv_ZIP
                           (cv$Pair (cv_MAP_o_total_colour_FST_toAList (cv_snd (cv_snd cv_v)) cv_colour)
                              (cv_MAP_o_total_colour_SND (cv_snd (cv_snd cv_v)) cv_colour)))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 18) (cv$Num 0)) -/
def cv_backend_cv_apply_colour' : cv → cv → cv
  | cv_colour, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv.Pair (cv.Num 25)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv.Pair (cv.Num 24)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv.Pair (cv.Num 23)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair
                          (cv_word_alloc_total_colour cv_colour
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (cv_apply_nummaps_key' cv_colour
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair (cv.Num 22)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 21)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Pair
                            (cv_word_alloc_total_colour cv_colour
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv_apply_nummaps_key' cv_colour
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
              (cv.Pair (cv.Num 20)
                (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv.Pair (cv.Num 19)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 17) (cv_snd cv_v)))
              (cv.Pair (cv.Num 16) (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv.Pair (cv.Num 15)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_MAP_total_colour (cv_snd (cv_snd cv_v)) cv_colour)))
                (cv.Pair (cv.Num 14) (cv_word_alloc_total_colour cv_colour (cv_snd cv_v))))
              (cv.Pair (cv.Num 13)
                (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv.Pair (cv.Num 12)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_apply_nummaps_key' cv_colour (cv_snd (cv_snd cv_v))))
              else
                cv.Pair (cv.Num 11)
                  (cv.Pair (cv_apply_nummap_key' cv_colour (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv_backend_cv_apply_colour' cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_apply_nummap_key' cv_colour (cv_snd (cv_snd (cv_snd cv_v))))))
            else
              cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_backend_cv_apply_colour_imm' cv_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_backend_cv_apply_colour' cv_colour (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_backend_cv_apply_colour' cv_colour (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv.Pair (cv.Num 9)
                  (cv.Pair (cv_backend_cv_apply_colour' cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_backend_cv_apply_colour' cv_colour (cv_snd (cv_snd cv_v))))
              else
                let cv0 :=
                  if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                    if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                            cv.Pair (cv.Num 1)
                              (cv.Pair (cv_MAP_total_colour (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_colour)
                                (cv.Pair
                                  (cv_apply_nummaps_key' cv_colour (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                  (cv.Pair
                                    (cv_backend_cv_apply_colour' cv_colour
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0;
                let cv1 := cv_MAP_total_colour (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_colour;
                let cv2 :=
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                          cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_word_alloc_total_colour cv_colour
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv.Pair
                                (cv_backend_cv_apply_colour' cv_colour
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0;
                cv.Pair (cv.Num 8) (cv.Pair cv0 (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv1 cv2)))
            else cv.Pair (cv.Num 7) (cv_backend_cv_apply_colour' cv_colour (cv_snd cv_v))
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_backend_cv_apply_colour_exp' cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_word_alloc_total_colour cv_colour (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd cv_v))))))
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_word_alloc_total_colour cv_colour (cv_fst (cv_snd cv_v)))
                    (cv_backend_cv_apply_colour_exp' cv_colour (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 2) (cv_backend_cv_apply_colour_inst' cv_colour (cv_snd cv_v))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv_ZIP
                    (cv.Pair (cv_MAP_o_total_colour_FST_toAList (cv_snd (cv_snd cv_v)) cv_colour)
                      (cv_MAP_o_total_colour_SND (cv_snd (cv_snd cv_v)) cv_colour))))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 18) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_v cv_m.
    cv_backend_cv_every_stack_var' cv_m cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v)) (cv$Num 1)
                  (cv_every_name' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v)) (cv$Num 1)
                     (cv_every_name' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 1)))
            (cv$Num 1))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) (cv_every_name' cv_m (cv_snd (cv_snd cv_v)))
                     (cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_if (cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv_backend_cv_every_stack_var' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_if (cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd cv_v)))
                        (cv_backend_cv_every_stack_var' cv_m (cv_snd (cv_snd cv_v))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_every_name' cv_m (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                    (cv_if
                                       (cv_backend_cv_every_stack_var' cv_m
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                             (cv_if
                                                (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                (cv_backend_cv_every_stack_var' cv_m
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                (cv$Num 0)) (cv$Num 0)) (cv$Num 1)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                              (cv$Num 0)) (cv$Num 0)) (cv$Num 1))) (cv_backend_cv_every_stack_var' cv_m (cv_snd cv_v))))
            (cv$Num 1))) (cv$Num 1) -/
def cv_backend_cv_every_stack_var' : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v)) (cv.Num 1)
              (cv_every_name' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v)) (cv.Num 1)
                (cv_every_name' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv.Num 1)))
          (cv.Num 1)
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then cv_every_name' cv_m (cv_snd (cv_snd cv_v))
              else cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd (cv_snd cv_v)))
            else
              if h : c2b (cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                cv_backend_cv_every_stack_var' cv_m (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              else cv.Num 0
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                if h : c2b (cv_backend_cv_every_stack_var' cv_m (cv_fst (cv_snd cv_v))) then
                  cv_backend_cv_every_stack_var' cv_m (cv_snd (cv_snd cv_v))
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_every_name' cv_m (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                          if h :
                              c2b
                                (cv_backend_cv_every_stack_var' cv_m
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                  cv_backend_cv_every_stack_var' cv_m
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                else cv.Num 0
                              else cv.Num 0
                            else cv.Num 1
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else cv.Num 1
            else cv_backend_cv_every_stack_var' cv_m (cv_snd cv_v)
        else cv.Num 1
    else cv.Num 1
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_k cv_col_opt cv_tree cv_prog cv_ls.
    cv_word_alloc_oracle_colour_ok cv_k cv_col_opt cv_tree cv_prog cv_ls =
    cv_if (cv_ispair cv_col_opt)
      (cv_if
         (cv_if (cv_word_alloc_every_even_colour (cv_snd cv_col_opt))
            (cv_sub (cv$Num 1)
               (cv_eq (cv_check_clash_tree' (cv_snd cv_col_opt) cv_tree (cv$Num 0) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
         (let
            cv0 = cv_backend_cv_apply_colour' (cv_snd cv_col_opt) cv_prog
          in
            cv_if
              (cv_if (cv_backend_cv_every_stack_var' (cv_mul (cv$Num 2) cv_k) cv0)
                 (cv_EVERY_lam_pair_CASE_lam_lam___ cv_ls (cv_snd cv_col_opt)) (cv$Num 0)) (cv$Pair (cv$Num 1) cv0)
              (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_word_alloc_oracle_colour_ok (cv_k : cv) (cv_col_opt : cv) (cv_tree : cv) (cv_prog : cv) (cv_ls : cv) : cv :=
  cv_if (cv_ispair cv_col_opt)
    (cv_if
      (cv_if (cv_word_alloc_every_even_colour (cv_snd cv_col_opt))
        (cv_sub (cv.Num 1) (cv_eq (cv_check_clash_tree' (cv_snd cv_col_opt) cv_tree (cv.Num 0) (cv.Num 0)) (cv.Num 0)))
        (cv.Num 0))
      (let cv0 := cv_backend_cv_apply_colour' (cv_snd cv_col_opt) cv_prog;
      cv_if
        (cv_if (cv_backend_cv_every_stack_var' (cv_mul (cv.Num 2) cv_k) cv0)
          (cv_EVERY_lam_pair_CASE_lam_lam___ cv_ls (cv_snd cv_col_opt)) (cv.Num 0))
        (cv.Pair (cv.Num 1) cv0) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_prog.
    cv_word_alloc_limit_var cv_bits cv_prog =
    (let
       cv0 = cv_wordLang_max_var cv_bits cv_prog
     in
       cv_add (cv_add cv0 (cv_sub (cv$Num 4) (cv_mod cv0 (cv$Num 4)))) (cv$Num 1)) -/
def cv_word_alloc_limit_var (cv_bits : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_wordLang_max_var cv_bits cv_prog;
  cv_add (cv_add cv0 (cv_sub (cv.Num 4) (cv_mod cv0 (cv.Num 4)))) (cv.Num 1)

/- HOL4: (∀cv_v.
     cv_word_alloc_get_reads_exp cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_APPEND (cv_word_alloc_get_reads_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v)))))
             (cv_backend_cv_get_reads_exp_list (cv_snd (cv_snd cv_v)))) (cv_word_alloc_get_reads_exp (cv_snd cv_v)))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0))) (cv$Num 0))) ∧
  ∀cv_v.
    cv_backend_cv_get_reads_exp_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_word_alloc_get_reads_exp (cv_fst cv_v)) (cv_backend_cv_get_reads_exp_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_word_alloc_get_reads_exp (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_APPEND (cv_word_alloc_get_reads_exp (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv_backend_cv_get_reads_exp_list (cv_snd (cv_snd cv_v))))
      (cv_word_alloc_get_reads_exp (cv_snd cv_v)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0))) (cv.Num 0))
def cv_backend_cv_get_reads_exp_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_APPEND (cv_word_alloc_get_reads_exp (cv_fst cv_v)) (cv_backend_cv_get_reads_exp_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_v cv_acc.
    cv_word_alloc_get_prefs cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v)) cv_acc
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) cv_acc
                     (cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd cv_v))) cv_acc))
                  (cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv_word_alloc_get_prefs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_acc)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_word_alloc_get_prefs (cv_fst (cv_snd cv_v))
                        (cv_word_alloc_get_prefs (cv_snd (cv_snd cv_v)) cv_acc))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                             (cv_word_alloc_get_prefs
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                (cv_word_alloc_get_prefs
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc))
                                             (cv$Num 0)) (cv$Num 0))
                                       (cv_word_alloc_get_prefs
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc)) (cv$Num 0))
                                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv_acc))
                  (cv_word_alloc_get_prefs (cv_snd cv_v) cv_acc)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) cv_acc
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) cv_acc
                  (cv_APPEND (cv_MAP_lam_pair_CASE_lam_lam____' (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv_v))) cv_acc)))))
      cv_acc -/
def cv_word_alloc_get_prefs : cv → cv → cv
  | cv_v, cv_acc =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then cv_acc
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then cv_acc
              else cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd cv_v))) cv_acc
            else
              cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_word_alloc_get_prefs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_acc)
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv_word_alloc_get_prefs (cv_fst (cv_snd cv_v)) (cv_word_alloc_get_prefs (cv_snd (cv_snd cv_v)) cv_acc)
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                cv_word_alloc_get_prefs
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                    cv_acc)
                              else cv.Num 0
                            else cv.Num 0
                          else cv_word_alloc_get_prefs (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else cv_acc
            else cv_word_alloc_get_prefs (cv_snd cv_v) cv_acc
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) cv_acc
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) cv_acc
              (cv_APPEND (cv_MAP_lam_pair_CASE_lam_lam____' (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv_v))) cv_acc))
    else cv_acc
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x cv_t.
    cv_word_alloc_add1_lhs_mem cv_x cv_t =
    (let
       cv0 = cv_lookup cv_x cv_t
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                     (cv_insert cv_x
                        (cv$Pair (cv_fst (cv_snd cv0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 1))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) cv_t) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0))
         (cv_insert cv_x (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0)))))
            cv_t)) -/
def cv_word_alloc_add1_lhs_mem (cv_x : cv) (cv_t : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_t;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
            (cv_insert cv_x
              (cv.Pair (cv_fst (cv_snd cv0))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 1))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
              cv_t)
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_insert cv_x (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))) cv_t)

/- HOL4: ∀cv_x cv_t.
    cv_word_alloc_add1_rhs_mem cv_x cv_t =
    (let
       cv0 = cv_lookup cv_x cv_t
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                     (cv_insert cv_x
                        (cv$Pair (cv_fst (cv_snd cv0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 1)))))) cv_t)
                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_insert cv_x (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1)))))
            cv_t)) -/
def cv_word_alloc_add1_rhs_mem (cv_x : cv) (cv_t : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_t;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
            (cv_insert cv_x
              (cv.Pair (cv_fst (cv_snd cv0))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv.Num 1))))))
              cv_t)
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_insert cv_x (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1))))) cv_t)

/- HOL4: ∀cv_lr cv_calls. cv_word_alloc_add_call cv_lr cv_calls = cv_union (cv_map_lam_one cv_lr) cv_calls -/
def cv_word_alloc_add_call (cv_lr : cv) (cv_calls : cv) : cv := cv_union (cv_map_lam_one cv_lr) cv_calls

/- HOL4: ∀cv_x cv_t.
    cv_word_alloc_add1_lhs_const cv_x cv_t =
    (let
       cv0 = cv_lookup cv_x cv_t
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                     (cv_insert cv_x
                        (cv$Pair (cv_add (cv_fst (cv_snd cv0)) (cv$Num 1))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) cv_t) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0))
         (cv_insert cv_x (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
            cv_t)) -/
def cv_word_alloc_add1_lhs_const (cv_x : cv) (cv_t : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_t;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
            (cv_insert cv_x
              (cv.Pair (cv_add (cv_fst (cv_snd cv0)) (cv.Num 1))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
              cv_t)
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_insert cv_x (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))) cv_t)

/- HOL4: ∀cv_v cv_tup.
    cv_word_alloc_get_heu_inst cv_v cv_tup =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) cv_tup
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup)))) cv_tup)
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) cv_tup
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) cv_tup
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup)
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))))
                        (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))
                     (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))))
                     (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))))
                     (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))
                           (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))
                              (cv$Num 0))) (cv$Num 0))))) (cv_word_alloc_add1_lhs_const (cv_fst (cv_snd cv_v)) cv_tup)))
      cv_tup -/
def cv_word_alloc_get_heu_inst (cv_v : cv) (cv_tup : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) cv_tup
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup))))
            cv_tup)
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) cv_tup
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) cv_tup
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup)
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v))) cv_tup)
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd cv_v))) cv_tup) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))))
                (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))
              (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))))
              (cv_word_alloc_add1_lhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup)))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))))
              (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_tup))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_tup)))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (cv_word_alloc_add1_lhs_const (cv_fst (cv_snd cv_v)) cv_tup)))
    cv_tup

/- HOL4: ∀cv_v0 cv_v cv_fc.
    cv_word_alloc_get_heu cv_fc cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_fst cv0)))
               (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_fst cv0)))
                  (cv_if (cv_lt (cv$Num 22) (cv_fst (cv_fst cv0)))
                     (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 24) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_fst cv0))))
                              (cv_if (cv_ispair (cv_snd cv0))
                                 (cv$Pair
                                    (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0))) (cv$Num 0))
                              (cv_if (cv_ispair (cv_snd cv0))
                                 (cv$Pair
                                    (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0))) (cv$Num 0)))) (cv_snd cv0))
                     (cv_if (cv_lt (cv$Num 20) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv$Pair (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                              (cv_snd (cv_snd cv0))) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_fst cv0)))
                     (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 17) (cv_fst (cv_fst cv0)))
                           (cv_if (cv_ispair (cv_snd cv0))
                              (cv$Pair
                                 (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv_snd cv0))
                        (cv_snd cv0)) (cv_snd cv0)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst cv0)))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_fst cv0)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                           (cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd cv0)))
                        (let
                           cv1 =
                             cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                               (cv_snd cv0)
                         in
                           cv_if (cv_ispair cv1)
                             (let
                                cv2 =
                                  cv_word_alloc_get_heu cv_fc (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                    (cv_snd cv0)
                              in
                                cv_if (cv_ispair cv2)
                                  (let
                                     cv3 = cv_word_alloc_heu_max_all (cv_fst cv1) (cv_fst cv2);
                                     cv4 = cv_word_alloc_heu_merge_call (cv_snd cv1) (cv_snd cv2)
                                   in
                                     cv$Pair
                                       (cv_if
                                          (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) cv3)
                                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                             (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                (cv_word_alloc_add1_rhs_reg
                                                   (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))) cv3))
                                             (cv$Num 0))) cv4) (cv$Num 0)) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst cv0)))
                           (cv_word_alloc_get_heu cv_fc (cv_snd (cv_snd (cv_fst cv0)))
                              (cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_fst cv0))) (cv_snd cv0)))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv0))))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                                       (cv_if
                                          (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))))
                                          (cv_if (cv_ispair (cv_snd cv0))
                                             (let
                                                cv1 =
                                                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                                    (cv_if
                                                       (cv_eq (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst cv0))))) cv_fc)
                                                       (cv_word_alloc_add_call (cv_fst (cv_snd cv0))
                                                          (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                                                    (cv_snd (cv_snd cv0));
                                                cv2 =
                                                  cv_word_alloc_get_heu cv_fc
                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                                                    (cv$Pair (cv_fst (cv_snd cv0)) cv1)
                                              in
                                                cv_if (cv_ispair cv2)
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                     (cv_if
                                                        (cv_ispair
                                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                        (cv_if
                                                           (cv_ispair
                                                              (cv_snd
                                                                 (cv_snd
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                           (let
                                                              cv3 =
                                                                cv_word_alloc_get_heu cv_fc
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                                  (cv$Pair (cv_fst (cv_snd cv0)) cv1)
                                                            in
                                                              cv_if (cv_ispair cv3)
                                                                (cv$Pair
                                                                   (cv_word_alloc_heu_max_all (cv_fst cv2) (cv_fst cv3))
                                                                   (cv_word_alloc_heu_merge_call (cv_snd cv2)
                                                                      (cv_snd cv3))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                                     (cv$Pair (cv_fst cv2) cv1)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                       (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                              (cv_if (cv_ispair (cv_snd cv0))
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                    (cv_if (cv_eq (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst cv0))))) cv_fc)
                                       (cv$Pair (cv_fst (cv_snd cv0))
                                          (cv_word_alloc_add_call (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                                       (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                                    (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0))))
                        (cv_word_alloc_get_heu cv_fc (cv_snd (cv_fst cv0)) (cv_snd cv0))))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv0)))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                           (cv_if (cv_ispair (cv_snd cv0))
                              (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                 (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                    (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                       (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                                       (cv$Pair
                                          (cv_word_alloc_add1_rhs_mem (cv_snd (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))) (cv$Num 0)))) (cv$Num 0)))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv$Pair (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                              (cv_snd (cv_snd cv0))) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                           (cv_if (cv_ispair (cv_snd cv0))
                              (cv$Pair (cv_word_alloc_get_heu_inst (cv_snd (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                                 (cv_snd (cv_snd cv0))) (cv$Num 0)))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv$Pair
                              (cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (cv_map_fst (cv_snd (cv_snd (cv_fst cv0))))
                                 (cv_FOLDR_add1_rhs_reg_MAP_SND (cv_map_snd (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd cv0))) (cv$Num 0)))))) (cv_snd cv0))
         (cv$Num 0)) -/
def cv_word_alloc_get_heu (cv_fc : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_fst cv0)))
        (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_fst cv0)))
          (cv_if (cv_lt (cv.Num 22) (cv_fst (cv_fst cv0)))
            (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 24) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_fst cv0))))
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv.Pair (cv_word_alloc_add1_rhs_mem (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd cv0)))
                      (cv_snd (cv_snd cv0)))
                    (cv.Num 0))
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv.Pair (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd cv0)))
                      (cv_snd (cv_snd cv0)))
                    (cv.Num 0))))
              (cv_snd cv0))
            (cv_if (cv_lt (cv.Num 20) (cv_fst (cv_fst cv0))) (cv_snd cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                  (cv_snd (cv_snd cv0)))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst (cv_fst cv0)))
            (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 17) (cv_fst (cv_fst cv0)))
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair
                    (cv_word_alloc_add1_lhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                      (cv_word_alloc_add1_rhs_reg (cv_snd (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd cv0))))
                    (cv_snd (cv_snd cv0)))
                  (cv.Num 0))
                (cv_snd cv0))
              (cv_snd cv0))
            (cv_snd cv0)))
        (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst cv0)))
          (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_fst cv0)))
            (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                (cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_snd cv0)))
              (let cv1 :=
                cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))) (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (let cv2 :=
                  cv_word_alloc_get_heu cv_fc (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))) (cv_snd cv0);
                cv_if (cv_ispair cv2)
                  (let cv3 := cv_word_alloc_heu_max_all (cv_fst cv1) (cv_fst cv2);
                  let cv4 := cv_word_alloc_heu_merge_call (cv_snd cv1) (cv_snd cv2);
                  cv.Pair
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) cv3)
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                        (cv_word_alloc_add1_rhs_reg (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                          (cv_word_alloc_add1_rhs_reg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))) cv3))
                        (cv.Num 0)))
                    cv4)
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_fst cv0)))
                (cv_word_alloc_get_heu cv_fc (cv_snd (cv_snd (cv_fst cv0)))
                  (cv_word_alloc_get_heu cv_fc (cv_fst (cv_snd (cv_fst cv0))) (cv_snd cv0)))
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))))
                          (cv_if (cv_ispair (cv_snd cv0))
                            (let cv1 :=
                              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                                (cv_if (cv_eq (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst cv0))))) cv_fc)
                                  (cv_word_alloc_add_call (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                                  (cv_snd (cv_snd cv0)))
                                (cv_snd (cv_snd cv0));
                            let cv2 :=
                              cv_word_alloc_get_heu cv_fc
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                                (cv.Pair (cv_fst (cv_snd cv0)) cv1);
                            cv_if (cv_ispair cv2)
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (let cv3 :=
                                      cv_word_alloc_get_heu cv_fc
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                        (cv.Pair (cv_fst (cv_snd cv0)) cv1);
                                    cv_if (cv_ispair cv3)
                                      (cv.Pair (cv_word_alloc_heu_max_all (cv_fst cv2) (cv_fst cv3))
                                        (cv_word_alloc_heu_merge_call (cv_snd cv2) (cv_snd cv3)))
                                      (cv.Num 0))
                                    (cv.Num 0))
                                  (cv.Num 0))
                                (cv.Pair (cv_fst cv2) cv1))
                              (cv.Num 0))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                      (cv_if (cv_eq (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst cv0))))) cv_fc)
                        (cv.Pair (cv_fst (cv_snd cv0))
                          (cv_word_alloc_add_call (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                    (cv.Num 0))))
              (cv_word_alloc_get_heu cv_fc (cv_snd (cv_fst cv0)) (cv_snd cv0))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                    (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_fst cv0)))))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                        (cv.Pair
                          (cv_word_alloc_add1_rhs_mem (cv_snd (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd cv0)))
                          (cv_snd (cv_snd cv0))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv0))))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))) (cv.Num 0))))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_word_alloc_add1_lhs_mem (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                  (cv_snd (cv_snd cv0)))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv0))) (cv_snd cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair (cv_word_alloc_get_heu_inst (cv_snd (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                    (cv_snd (cv_snd cv0)))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair
                  (cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (cv_map_fst (cv_snd (cv_snd (cv_fst cv0))))
                    (cv_FOLDR_add1_rhs_reg_MAP_SND (cv_map_snd (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd cv0))))
                  (cv_snd (cv_snd cv0)))
                (cv.Num 0))))))
      (cv_snd cv0))
    (cv.Num 0)

/- HOL4: ∀cv_alg cv_fc cv_prog.
    cv_word_alloc_get_heuristics cv_alg cv_fc cv_prog =
    cv_if (cv_eq (cv_mod cv_alg (cv$Num 2)) (cv$Num 1))
      (let
         cv0 = cv_word_alloc_get_heu cv_fc cv_prog (cv$Pair (cv$Num 0) (cv$Num 0))
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_word_alloc_get_prefs cv_prog (cv$Num 0);
              cv2 = cv_mapi_lam_lam_get_spillcost___l (cv_fst cv0) (cv_snd cv0);
              cv3 = cv_word_alloc_canonize_moves cv1;
              cv4 = cv_MAP_get_coalescecost cv3 cv2
            in
              cv$Pair cv4 (cv$Pair (cv$Num 1) cv2)) (cv$Num 0))
      (let cv0 = cv_word_alloc_get_prefs cv_prog (cv$Num 0) in cv$Pair cv0 (cv$Num 0)) -/
def cv_word_alloc_get_heuristics (cv_alg : cv) (cv_fc : cv) (cv_prog : cv) : cv :=
  cv_if (cv_eq (cv_mod cv_alg (cv.Num 2)) (cv.Num 1))
    (let cv0 := cv_word_alloc_get_heu cv_fc cv_prog (cv.Pair (cv.Num 0) (cv.Num 0));
    cv_if (cv_ispair cv0)
      (let cv1 := cv_word_alloc_get_prefs cv_prog (cv.Num 0);
      let cv2 := cv_mapi_lam_lam_get_spillcost___l (cv_fst cv0) (cv_snd cv0);
      let cv3 := cv_word_alloc_canonize_moves cv1;
      let cv4 := cv_MAP_get_coalescecost cv3 cv2;
      cv.Pair cv4 (cv.Pair (cv.Num 1) cv2))
      (cv.Num 0))
    (let cv0 := cv_word_alloc_get_prefs cv_prog (cv.Num 0);
    cv.Pair cv0 (cv.Num 0))

/- HOL4: ∀cv_bits cv_v.
    cv_word_alloc_get_delta_inst cv_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                        (cv_if (cv_eq cv_bits (cv$Num 64))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)))
                           (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))
                           (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))
                              (cv$Num 0))) (cv$Num 0)))))
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_word_alloc_get_delta_inst (cv_bits : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
                (cv_if (cv_eq cv_bits (cv.Num 64))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
                      (cv.Num 0))))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0)))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0)))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
              (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
              (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)))))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v cv_lt cv_bits.
    cv_word_alloc_get_clash_tree cv_bits cv_v cv_lt =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                     (cv_if
                        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 4)) (cv$Num 1)
                           (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 5)) (cv$Num 1)
                              (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 6)) (cv$Num 1)
                                 (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 7)))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                              (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 1)
                           (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                           (cv$Pair (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0))))
                     (let
                        cv0 = cv_oEL (cv_snd cv_v) cv_lt
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 0))
                          (cv$Pair (cv$Num 1) (cv$Num 0))))
                  (let
                     cv0 = cv_oEL (cv_snd cv_v) cv_lt
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0))) (cv$Num 0))
                       (cv$Pair (cv$Num 1) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0)))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))))
                           (cv$Pair (cv$Num 1)
                              (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair
                                       (cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))
                                             cv_lt)) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v))))))))))
                  (let
                     cv0 = cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_lt;
                     cv1 = cv_word_alloc_get_clash_tree cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_lt
                   in
                     cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                       (cv$Pair (cv$Num 3)
                          (cv$Pair
                             (cv$Pair (cv$Num 0)
                                (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))))
                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair cv0 cv1)))))
                       (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv$Pair (cv$Num 3)
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))
                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair cv0 cv1))))) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd cv_v)) cv_lt)
                           (cv_word_alloc_get_clash_tree cv_bits (cv_snd (cv_snd cv_v)) cv_lt)))
                     (let
                        cv0 = cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                      in
                        cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                   (let
                                      cv1 =
                                        cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                                      cv2 = cv_union cv1 cv0;
                                      cv3 =
                                        cv$Pair (cv$Num 3)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv_word_alloc_numset_list_insert
                                                   (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv1))
                                             (cv_word_alloc_get_clash_tree cv_bits
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_lt))
                                    in
                                      cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                              (let
                                                 cv4 =
                                                   cv$Pair (cv$Num 3)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1)
                                                           (cv_insert
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                              (cv$Num 0) cv1))
                                                        (cv_word_alloc_get_clash_tree cv_bits
                                                           (cv_fst
                                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                           cv_lt))
                                               in
                                                 cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 1) cv2) (cv$Pair cv3 cv4)))
                                              (cv$Num 0)) (cv$Num 0))
                                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 1) cv2) cv3))) (cv$Num 0))
                                (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 1) cv0)))
                  (cv_word_alloc_get_clash_tree cv_bits (cv_snd cv_v) cv_lt)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_snd (cv_snd cv_v)) (cv_word_alloc_get_reads_exp (cv_fst (cv_snd cv_v))))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_word_alloc_get_reads_exp (cv_snd (cv_snd cv_v))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))
                           (cv_word_alloc_get_reads_exp (cv_snd (cv_snd cv_v)))))
                     (cv_word_alloc_get_delta_inst cv_bits (cv_snd cv_v)))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv_map_fst (cv_snd (cv_snd cv_v))) (cv_map_snd (cv_snd (cv_snd cv_v)))))))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_word_alloc_get_clash_tree : cv → cv → cv → cv
  | cv_bits, cv_v, cv_lt =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (HOL.cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (HOL.cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (HOL.cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                (cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 4)) (cv.Num 1)
                    (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 5)) (cv.Num 1)
                      (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 6)) (cv.Num 1)
                        (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 7)))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                      (cv_word_alloc_get_reads_exp (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)))))))
                  (cv.Pair (cv.Num 1)
                    (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
            (cv_if (HOL.cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))))))))
                    (cv.Pair (cv.Num 3)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv_union (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))))))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)))))
          (cv_if (HOL.cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                    (cv.Pair (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0))))
                (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0)) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 0))
                  (cv.Pair (cv.Num 1) (cv.Num 0))))
              (let cv0 := cv_oEL (cv_snd cv_v) cv_lt;
              cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0))) (cv.Num 0))
                (cv.Pair (cv.Num 1) (cv.Num 0))))
            (cv_if (HOL.cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0)))))
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))))
      else
        if h : c2b (HOL.cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (HOL.cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (HOL.cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))))
                    (cv.Pair (cv.Num 1) (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
              else
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair
                            (cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v)))) cv_lt))
                            (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v))))))))
            else
              let cv0 := cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_lt;
              let cv1 := cv_word_alloc_get_clash_tree cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_lt;
              cv_if (HOL.cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))))
                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair cv0 cv1)))))
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair cv0 cv1)))))
                  (cv.Num 0))
          else
            if h : c2b (HOL.cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (HOL.cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv.Pair (cv.Num 3)
                  (cv.Pair (cv_word_alloc_get_clash_tree cv_bits (cv_fst (cv_snd cv_v)) cv_lt)
                    (cv_word_alloc_get_clash_tree cv_bits (cv_snd (cv_snd cv_v)) cv_lt))
              else
                let cv0 := cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0);
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        let cv1 :=
                          cv_union (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                            (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                        let cv2 := cv_union cv1 cv0;
                        let cv3 :=
                          cv.Pair (cv.Num 3)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv_word_alloc_numset_list_insert (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv1))
                              (cv_word_alloc_get_clash_tree cv_bits
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_lt));
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                              let cv4 :=
                                cv.Pair (cv.Num 3)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                                        cv1))
                                    (cv_word_alloc_get_clash_tree cv_bits
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_lt));
                              cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 1) cv2) (cv.Pair cv3 cv4))
                            else cv.Num 0
                          else cv.Num 0
                        else cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 1) cv2) cv3)
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else cv.Pair (cv.Num 1) cv0
            else cv_word_alloc_get_clash_tree cv_bits (cv_snd cv_v) cv_lt
        else
          cv_if (HOL.cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (HOL.cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_snd (cv_snd cv_v)) (cv_word_alloc_get_reads_exp (cv_fst (cv_snd cv_v))))))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_word_alloc_get_reads_exp (cv_snd (cv_snd cv_v))))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))))
            (cv_if (HOL.cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (HOL.cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))
                    (cv_word_alloc_get_reads_exp (cv_snd (cv_snd cv_v)))))
                (cv_word_alloc_get_delta_inst cv_bits (cv_snd cv_v)))
              (cv.Pair (cv.Num 0) (cv.Pair (cv_map_fst (cv_snd (cv_snd cv_v))) (cv_map_snd (cv_snd (cv_snd cv_v))))))
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_n cv_prog.
    cv_word_alloc_full_ssa_cc_trans cv_bits cv_n cv_prog =
    (let
       cv0 = cv_word_alloc_limit_var cv_bits cv_prog;
       cv1 = cv_word_alloc_setup_ssa cv_bits cv_n cv0 cv_prog
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_ispair (cv_snd cv1))
            (let
               cv2 = cv_word_alloc_ssa_cc_trans cv_bits cv_prog (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)) (cv$Num 0)
             in
               cv_if (cv_ispair cv2)
                 (cv_if (cv_ispair (cv_snd cv2)) (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv1) (cv_fst cv2))) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_alloc_full_ssa_cc_trans (cv_bits : cv) (cv_n : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_word_alloc_limit_var cv_bits cv_prog;
  let cv1 := cv_word_alloc_setup_ssa cv_bits cv_n cv0 cv_prog;
  cv_if (cv_ispair cv1)
    (cv_if (cv_ispair (cv_snd cv1))
      (let cv2 := cv_word_alloc_ssa_cc_trans cv_bits cv_prog (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)) (cv.Num 0);
      cv_if (cv_ispair cv2)
        (cv_if (cv_ispair (cv_snd cv2)) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv1) (cv_fst cv2))) (cv.Num 0)) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_aw cv_endh cv_ib cv_gs.
    cv_stack_alloc_SetNewTrigger cv_aw cv_endh cv_ib cv_gs =
    cv_stackLang_list_Seq
      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_get_gen_size cv_aw cv_gs))))
         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Num 8)))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair cv_endh (cv$Pair (cv$Num 0) cv_endh)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) cv_ib)))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) cv_endh))
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv_sub (cv_asm_arch_bytes cv_aw) (cv$Num 1)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 7)
                                                                                       (cv$Pair (cv$Num 7)
                                                                                          (cv$Pair (cv$Num 0) cv_ib)))))))
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 2) (cv$Num 7)))))
                                                                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) cv_endh))))))))))))
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) cv_endh))
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) cv_ib)))))))
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Num 1)))))))))))))))
                     (cv$Num 0)))))) -/
def cv_stack_alloc_SetNewTrigger (cv_aw : cv) (cv_endh : cv) (cv_ib : cv) (cv_gs : cv) : cv :=
  cv_stackLang_list_Seq
    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_get_gen_size cv_aw cv_gs))))
      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Num 8)))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair cv_endh (cv.Pair (cv.Num 0) cv_endh)))))))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) cv_ib)))))))
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                      (cv.Pair
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) cv_endh))
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 7)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv_sub (cv_asm_arch_bytes cv_aw) (cv.Num 1)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 7)
                                                          (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) cv_ib)))))))
                                                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Num 7)))))
                                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) cv_endh))))))))))))
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) cv_endh))
                                  (cv.Pair (cv.Num 6)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) cv_ib)))))))
                                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Num 1)))))))))))))))
              (cv.Num 0))))))

/- HOL4: ∀cv_aw.
    cv_stack_alloc_memcpy_code cv_aw =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_memcpy_code (cv_aw : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_i cv_n.
    cv_stack_alloc_clear_top_inst cv_aw cv_i cv_n =
    cv$Pair (cv$Num 6)
      (cv$Pair
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair cv_i
                        (cv$Pair cv_i
                           (cv$Pair (cv$Num 1) (cv_sub (cv_sub (cv_asm_arch_width_bits cv_aw) cv_n) (cv$Num 1)))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair cv_i
                        (cv$Pair cv_i
                           (cv$Pair (cv$Num 1) (cv_sub (cv_sub (cv_asm_arch_width_bits cv_aw) cv_n) (cv$Num 1)))))))))) -/
def cv_stack_alloc_clear_top_inst (cv_aw : cv) (cv_i : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 0)
              (cv.Pair cv_i
                (cv.Pair cv_i
                  (cv.Pair (cv.Num 1) (cv_sub (cv_sub (cv_asm_arch_width_bits cv_aw) cv_n) (cv.Num 1)))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 1)
              (cv.Pair cv_i
                (cv.Pair cv_i
                  (cv.Pair (cv.Num 1) (cv_sub (cv_sub (cv_asm_arch_width_bits cv_aw) cv_n) (cv.Num 1))))))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_code cv_aw cv_conf =
    cv$Pair (cv$Num 7)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
               (cv$Pair (cv$Num 0)
                  (cv_stackLang_list_Seq
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Num 6)))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                      (cv$Pair
                                                         (cv_stackLang_list_Seq
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1) (cv$Num 2))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv_data_to_word_shift_length
                                                                                          cv_conf))))))))
                                                                  (cv$Pair
                                                                     (cv_stack_alloc_clear_top_inst cv_aw (cv$Num 5)
                                                                        (cv_sub
                                                                           (cv_data_to_word_small_shift_length cv_conf)
                                                                           (cv$Num 1)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 5)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                                        (cv$Num 0))))))
                                                         (cv_stackLang_list_Seq
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv_sub
                                                                                       (cv_asm_arch_width_bits cv_aw)
                                                                                       (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                          cv_conf)))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 6)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 1))))))))
                                                                           (cv$Pair (cv_stack_alloc_memcpy_code cv_aw)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 6)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 6))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv_asm_arch_shift
                                                                                                            cv_aw))))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 0))))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 4)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 4))))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     2))))))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Num 0))))))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        4)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Num
                                                                                                                           4))))))))
                                                                                                   (cv$Pair
                                                                                                      (cv_stack_alloc_clear_top_inst
                                                                                                         cv_aw
                                                                                                         (cv$Num 5)
                                                                                                         (cv_sub
                                                                                                            (cv_data_to_word_small_shift_length
                                                                                                               cv_conf)
                                                                                                            (cv$Num 1)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv_data_to_word_shift_length
                                                                                                                                 cv_conf))))))))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     2)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           3)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              5)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 5)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    1))))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 4)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    4)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Num
                                                                                                                                       6))))))))
                                                                                                               (cv$Num 0))))))))))))))))))))))))
                                          (cv$Num 0))))))))))))) -/
def cv_stack_alloc_word_gc_move_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 7)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
          (cv.Pair (cv.Num 0)
            (cv_stackLang_list_Seq
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Num 6)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                    (cv.Pair
                                      (cv_stackLang_list_Seq
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv_data_to_word_shift_length cv_conf))))))))
                                            (cv.Pair
                                              (cv_stack_alloc_clear_top_inst cv_aw (cv.Num 5)
                                                (cv_sub (cv_data_to_word_small_shift_length cv_conf) (cv.Num 1)))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 5)
                                                          (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                (cv.Num 0))))))
                                      (cv_stackLang_list_Seq
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                            cv_conf)))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 6)
                                                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                  (cv.Pair (cv_stack_alloc_memcpy_code cv_aw)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 6)
                                                                  (cv.Pair (cv.Num 0) (cv.Num 6))))))))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 1)
                                                                  (cv.Pair (cv.Num 2)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Num 4)
                                                                        (cv.Pair (cv.Num 0) (cv.Num 4))))))))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 1)
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 4)
                                                                              (cv.Pair (cv.Num 0) (cv.Num 4))))))))
                                                                  (cv.Pair
                                                                    (cv_stack_alloc_clear_top_inst cv_aw (cv.Num 5)
                                                                      (cv_sub
                                                                        (cv_data_to_word_small_shift_length cv_conf)
                                                                        (cv.Num 1)))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv_data_to_word_shift_length
                                                                                      cv_conf))))))))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 1)
                                                                          (cv.Pair (cv.Num 2)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 5)
                                                                                  (cv.Pair (cv.Num 5)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Num 1))))))))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 4)
                                                                                    (cv.Pair (cv.Num 4)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Num 6))))))))
                                                                          (cv.Num 0))))))))))))))))))))))))
                            (cv.Num 0)))))))))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_list_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                              (cv$Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gc_move_list_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                    (cv.Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_loop_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                          (cv$Pair
                                             (cv_stackLang_list_Seq
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                                           (cv_data_to_word_recordtype.config.seldef.len_size
                                                                              cv_conf)))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                                      (cv$Pair (cv_stack_alloc_word_gc_move_list_code cv_aw cv_conf)
                                                         (cv$Num 0)))))
                                             (cv_stackLang_list_Seq
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                                           (cv_data_to_word_recordtype.config.seldef.len_size
                                                                              cv_conf)))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 7)
                                                                           (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 8)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 7))))))))
                                                            (cv$Num 0))))))))))) (cv$Num 0))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gc_move_loop_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                            (cv.Pair
                              (cv_stackLang_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 1)
                                                (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                    cv_conf)))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                    (cv.Pair (cv_stack_alloc_word_gc_move_list_code cv_aw cv_conf) (cv.Num 0)))))
                              (cv_stackLang_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 1)
                                                (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                    cv_conf)))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 7)
                                                (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 8)
                                                  (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 7))))))))
                                        (cv.Num 0)))))))))))
                    (cv.Num 0))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_bitmap_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv_stackLang_list_Seq
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                             (cv$Num 0))))
                                    (cv_stackLang_list_Seq
                                       (cv$Pair (cv$Pair (cv$Num 28) (cv$Pair (cv$Num 5) (cv$Num 8)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                             (cv$Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                                                (cv$Pair (cv$Pair (cv$Num 26) (cv$Pair (cv$Num 5) (cv$Num 8)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                                      (cv$Num 0)))))))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gc_move_bitmap_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv_stackLang_list_Seq
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv.Num 0))))
                        (cv_stackLang_list_Seq
                          (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 5) (cv.Num 8)))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                              (cv.Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                                (cv.Pair (cv.Pair (cv.Num 26) (cv.Pair (cv.Num 5) (cv.Num 8)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                    (cv.Num 0))))))))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_bitmaps_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 7) (cv$Num 9)))
                           (cv$Pair (cv_stack_alloc_word_gc_move_bitmap_code cv_aw cv_conf)
                              (cv$Pair (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 0) (cv$Num 9)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv_sub (cv_asm_arch_width_bits cv_aw) (cv$Num 1)))))))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gc_move_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 7) (cv.Num 9)))
                  (cv.Pair (cv_stack_alloc_word_gc_move_bitmap_code cv_aw cv_conf)
                    (cv.Pair (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 0) (cv.Num 9)))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 1) (cv_sub (cv_asm_arch_width_bits cv_aw) (cv.Num 1)))))))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_move_roots_bitmaps_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 0) (cv$Num 9))))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                 (cv$Pair (cv_stack_alloc_word_gc_move_bitmaps_code cv_aw cv_conf)
                                    (cv$Pair (cv$Pair (cv$Num 28) (cv$Pair (cv$Num 9) (cv$Num 8))) (cv$Num 0)))))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gc_move_roots_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) (cv.Num 9))))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                      (cv.Pair (cv_stack_alloc_word_gc_move_bitmaps_code cv_aw cv_conf)
                        (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8))) (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_gen_sizes cv_partial_code cv_full_code.
    cv_stack_alloc_word_gc_partial_or_full cv_gen_sizes cv_partial_code cv_full_code =
    cv_if (cv_ispair cv_gen_sizes)
      (cv_stackLang_list_Seq
         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 8) (cv$Num 2)))
            (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Num 1)))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 0) (cv$Num 8))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                 (cv$Pair (cv_stackLang_list_Seq cv_partial_code) (cv_stackLang_list_Seq cv_full_code))))))
                     (cv$Num 0))))))
      (cv_stackLang_list_Seq
         (cv_APPEND
            (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 8) (cv$Num 2)))
               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Num 1)))
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 0) (cv$Num 8))))))))
                     (cv$Num 0)))) cv_full_code)) -/
def cv_stack_alloc_word_gc_partial_or_full (cv_gen_sizes : cv) (cv_partial_code : cv) (cv_full_code : cv) : cv :=
  cv_if (cv_ispair cv_gen_sizes)
    (cv_stackLang_list_Seq
      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 2)))
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Num 1)))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 8))))))))
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                      (cv.Pair (cv_stackLang_list_Seq cv_partial_code) (cv_stackLang_list_Seq cv_full_code))))))
              (cv.Num 0))))))
    (cv_stackLang_list_Seq
      (cv_APPEND
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 2)))
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Num 1)))
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 8))))))))
              (cv.Num 0))))
        cv_full_code))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf =
    cv$Pair (cv$Num 7)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
               (cv$Pair (cv$Num 0)
                  (cv_stackLang_list_Seq
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Num 6)))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                      (cv$Pair
                                                         (cv_stackLang_list_Seq
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1) (cv$Num 2))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv_data_to_word_shift_length
                                                                                          cv_conf))))))))
                                                                  (cv$Pair
                                                                     (cv_stack_alloc_clear_top_inst cv_aw (cv$Num 5)
                                                                        (cv_sub
                                                                           (cv_data_to_word_small_shift_length cv_conf)
                                                                           (cv$Num 1)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 5)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                                        (cv$Num 0))))))
                                                         (cv_stackLang_list_Seq
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv_sub
                                                                                          (cv_asm_arch_width_bits cv_aw)
                                                                                          (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                             cv_conf)))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2) (cv$Num 12))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair (cv$Num 6)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 2))))))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 7)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 6)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1) (cv$Num 8))
                                                                                          (cv$Pair
                                                                                             (cv_stackLang_list_Seq
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 17)
                                                                                                            (cv$Num 0))
                                                                                                         (cv$Num 3)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  17)
                                                                                                               (cv$Num 1))
                                                                                                            (cv$Num 4)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 2)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     17)
                                                                                                                  (cv$Num
                                                                                                                     2))))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     4)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        17)
                                                                                                                     (cv$Num
                                                                                                                        3))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 6)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Num
                                                                                                                                       1))))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           2)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv_asm_arch_shift
                                                                                                                                          cv_aw))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       4)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             6))))))))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          3)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                1))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       17)
                                                                                                                                    (cv$Num
                                                                                                                                       2))
                                                                                                                                 (cv$Num
                                                                                                                                    3)))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          17)
                                                                                                                                       (cv$Num
                                                                                                                                          3))
                                                                                                                                    (cv$Num
                                                                                                                                       4)))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             2)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      4)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             1)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      3)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            6)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Num
                                                                                                                                                               6))))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv_stack_alloc_memcpy_code
                                                                                                                                             cv_aw)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         17)
                                                                                                                                                      (cv$Num
                                                                                                                                                         3))))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      1)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         2)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        1)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2))))))))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         1)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               4)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     4)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            2)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  17)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  3))))
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv_stack_alloc_clear_top_inst
                                                                                                                                                            cv_aw
                                                                                                                                                            (cv$Num
                                                                                                                                                               5)
                                                                                                                                                            (cv_sub
                                                                                                                                                               (cv_data_to_word_small_shift_length
                                                                                                                                                                  cv_conf)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  1)))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  1)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     2)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        1)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              1)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 1)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    1)
                                                                                                                                                                                 (cv_data_to_word_shift_length
                                                                                                                                                                                    cv_conf))))))))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     1)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              3)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 5)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    5)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0)
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       1))))))))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           3)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              17)
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0))))
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           2)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              4)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 17)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 1))))
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)))))))))))))))))))))))))
                                                                                             (cv_stackLang_list_Seq
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     6)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Num
                                                                                                                           1))))))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 2)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Num
                                                                                                                              0))))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Num
                                                                                                                                 1))))))))
                                                                                                         (cv$Pair
                                                                                                            (cv_stack_alloc_memcpy_code
                                                                                                               cv_aw)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    6)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Num
                                                                                                                                       6))))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           2)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv_asm_arch_shift
                                                                                                                                          cv_aw))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       2)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             4)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                4))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Num
                                                                                                                                                   2))))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Num
                                                                                                                                                0))))))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      4)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         4))))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv_stack_alloc_clear_top_inst
                                                                                                                                       cv_aw
                                                                                                                                       (cv$Num
                                                                                                                                          5)
                                                                                                                                       (cv_sub
                                                                                                                                          (cv_data_to_word_small_shift_length
                                                                                                                                             cv_conf)
                                                                                                                                          (cv$Num
                                                                                                                                             1)))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             1)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         1)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv_data_to_word_shift_length
                                                                                                                                                               cv_conf))))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                1)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         3)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            5)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               5)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  1))))))))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      2)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               4)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  4)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     6))))))))
                                                                                                                                             (cv$Num
                                                                                                                                                0))))))))))))))))))))))
                                                                              (cv$Num 0))))))))))))) (cv$Num 0))))))))))))) -/
def cv_stack_alloc_word_gen_gc_move_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 7)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
          (cv.Pair (cv.Num 0)
            (cv_stackLang_list_Seq
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Num 6)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                    (cv.Pair
                                      (cv_stackLang_list_Seq
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv_data_to_word_shift_length cv_conf))))))))
                                            (cv.Pair
                                              (cv_stack_alloc_clear_top_inst cv_aw (cv.Num 5)
                                                (cv_sub (cv_data_to_word_small_shift_length cv_conf) (cv.Num 1)))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 5)
                                                          (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                (cv.Num 0))))))
                                      (cv_stackLang_list_Seq
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 6)
                                                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                              cv_conf)))))))))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 12))))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 6)
                                                            (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 7)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 6)
                                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                                            (cv.Pair
                                                              (cv_stackLang_list_Seq
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 0))
                                                                      (cv.Num 3)))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 1))
                                                                        (cv.Num 4)))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 2)
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 17) (cv.Num 2))))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 17) (cv.Num 3))))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 3)
                                                                                  (cv.Pair (cv.Num 6)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Num 1))))))))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv_asm_arch_shift
                                                                                            cv_aw))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 4)
                                                                                        (cv.Pair (cv.Num 4)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 6))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 3)
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 1))))))))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 17) (cv.Num 2))
                                                                                      (cv.Num 3)))
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 3)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 17) (cv.Num 3))
                                                                                        (cv.Num 4)))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Num 0))))))))
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv.Pair (cv.Num 2)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 3)
                                                                                                (cv.Pair (cv.Num 4)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv.Num 0))))))))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 1)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 3)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair (cv.Num 6)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num
                                                                                                          6))))))))
                                                                                          (cv.Pair
                                                                                            (cv_stack_alloc_memcpy_code
                                                                                              cv_aw)
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 17)
                                                                                                    (cv.Num 3))))
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Pair (cv.Num 2)
                                                                                                    (cv.Pair (cv.Num 1)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Num
                                                                                                                2))))))))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Pair (cv.Num 3)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 4)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 4)
                                                                                                            (cv.Num
                                                                                                              0))))))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 2)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 17)
                                                                                                          (cv.Num 3))))
                                                                                                    (cv.Pair
                                                                                                      (cv_stack_alloc_clear_top_inst
                                                                                                        cv_aw (cv.Num 5)
                                                                                                        (cv_sub
                                                                                                          (cv_data_to_word_small_shift_length
                                                                                                            cv_conf)
                                                                                                          (cv.Num 1)))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 1)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    1)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      1)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        1)
                                                                                                                      (cv_data_to_word_shift_length
                                                                                                                        cv_conf))))))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 1)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    3)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      5)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        5)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Num
                                                                                                                          1))))))))
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  3)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    17)
                                                                                                                  (cv.Num
                                                                                                                    0))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    4)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      17)
                                                                                                                    (cv.Num
                                                                                                                      1))))
                                                                                                              (cv.Num
                                                                                                                0)))))))))))))))))))))))))
                                                              (cv_stackLang_list_Seq
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 6)
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Num 2)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                                      (cv.Pair (cv_stack_alloc_memcpy_code cv_aw)
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 3)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 6)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Num 6))))))))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv_asm_arch_shift
                                                                                            cv_aw))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 2)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 0))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 4)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 4))))))))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Num 2))))))))
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Pair (cv.Num 4)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Num 0))))))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 4)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Num 4))))))))
                                                                                      (cv.Pair
                                                                                        (cv_stack_alloc_clear_top_inst
                                                                                          cv_aw (cv.Num 5)
                                                                                          (cv_sub
                                                                                            (cv_data_to_word_small_shift_length
                                                                                              cv_conf)
                                                                                            (cv.Num 1)))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 1)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Pair (cv.Num 1)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv_data_to_word_shift_length
                                                                                                          cv_conf))))))))
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 3)
                                                                                                    (cv.Pair (cv.Num 5)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 5)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Num
                                                                                                            1))))))))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 2)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 4)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 4)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Num
                                                                                                              6))))))))
                                                                                              (cv.Num
                                                                                                0))))))))))))))))))))))
                                                    (cv.Num 0)))))))))))))
                            (cv.Num 0)))))))))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_list_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                              (cv$Pair (cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_list_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                    (cv.Pair (cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_data_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                          (cv$Pair
                                             (cv_stackLang_list_Seq
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                                           (cv_data_to_word_recordtype.config.seldef.len_size
                                                                              cv_conf)))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                                      (cv$Pair (cv_stack_alloc_word_gen_gc_move_list_code cv_aw cv_conf)
                                                         (cv$Num 0)))))
                                             (cv_stackLang_list_Seq
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                                           (cv_data_to_word_recordtype.config.seldef.len_size
                                                                              cv_conf)))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 7)
                                                                           (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 8)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 7))))))))
                                                            (cv$Num 0))))))))))) (cv$Num 0))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_data_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                            (cv.Pair
                              (cv_stackLang_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 1)
                                                (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                    cv_conf)))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                    (cv.Pair (cv_stack_alloc_word_gen_gc_move_list_code cv_aw cv_conf) (cv.Num 0)))))
                              (cv_stackLang_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 1)
                                                (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                    cv_conf)))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 7)
                                                (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 8)
                                                  (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 7))))))))
                                        (cv.Num 0)))))))))))
                    (cv.Num 0))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_refs_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv$Num 1)
                                                   (cv_sub (cv_asm_arch_width_bits cv_aw)
                                                      (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                 (cv$Pair (cv_stack_alloc_word_gen_gc_move_list_code cv_aw cv_conf)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 17) (cv$Num 4))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_refs_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 7)
                                (cv.Pair (cv.Num 1)
                                  (cv_sub (cv_asm_arch_width_bits cv_aw)
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf)))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                      (cv.Pair (cv_stack_alloc_word_gen_gc_move_list_code cv_aw cv_conf)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 17) (cv.Num 4))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_loop_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                 (cv$Pair
                                    (cv_stackLang_list_Seq
                                       (cv$Pair (cv_stack_alloc_word_gen_gc_move_data_code cv_aw cv_conf)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 17) (cv$Num 2))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 17) (cv$Num 4))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 0) (cv$Num 7))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 7)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                                                         (cv$Num 0))))))))
                                    (cv_stackLang_list_Seq
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 6)) (cv$Num 8)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 5)) (cv$Num 8)))
                                                   (cv$Pair (cv_stack_alloc_word_gen_gc_move_refs_code cv_aw cv_conf)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 8))))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 17) (cv$Num 5))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 17) (cv$Num 5))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 4))
                                                                        (cv$Num 2)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 17) (cv$Num 2))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 3))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 4))))))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 7)
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 1))))))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 7)
                                                                                                (cv$Pair (cv$Num 7)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 2))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair (cv$Num 17)
                                                                                             (cv$Num 6))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 8)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 8))))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 5)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 5)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 3))))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 7)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     5))))))))
                                                                                             (cv$Num 0)))))))))))))))))))))))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_loop_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
                      (cv.Pair
                        (cv_stackLang_list_Seq
                          (cv.Pair (cv_stack_alloc_word_gen_gc_move_data_code cv_aw cv_conf)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 17) (cv.Num 2))))
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 17) (cv.Num 4))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 7))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 7)
                                                (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                      (cv.Num 0))))))))
                        (cv_stackLang_list_Seq
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 6)) (cv.Num 8)))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 5)) (cv.Num 8)))
                                  (cv.Pair (cv_stack_alloc_word_gen_gc_move_refs_code cv_aw cv_conf)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 7)
                                                (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 8))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 17) (cv.Num 5))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 17) (cv.Num 5))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 4)) (cv.Num 2)))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 17) (cv.Num 2))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 4)
                                                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 4))))))))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 7)
                                                              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 7)
                                                                (cv.Pair (cv.Num 7)
                                                                  (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 17) (cv.Num 6))))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 5)
                                                                    (cv.Pair (cv.Num 8)
                                                                      (cv.Pair (cv.Num 0) (cv.Num 8))))))))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 5)
                                                                      (cv.Pair (cv.Num 5)
                                                                        (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 7)
                                                                        (cv.Pair (cv.Num 7)
                                                                          (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                                              (cv.Num 0)))))))))))))))))))))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_bitmap_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv_stackLang_list_Seq
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                             (cv$Num 0))))
                                    (cv_stackLang_list_Seq
                                       (cv$Pair (cv$Pair (cv$Num 28) (cv$Pair (cv$Num 5) (cv$Num 8)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                             (cv$Pair (cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf)
                                                (cv$Pair (cv$Pair (cv$Num 26) (cv$Pair (cv$Num 5) (cv$Num 8)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                                      (cv$Num 0)))))))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_bitmap_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv_stackLang_list_Seq
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv.Num 0))))
                        (cv_stackLang_list_Seq
                          (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 5) (cv.Num 8)))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                              (cv.Pair (cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf)
                                (cv.Pair (cv.Pair (cv.Num 26) (cv.Pair (cv.Num 5) (cv.Num 8)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                    (cv.Num 0))))))))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_bitmaps_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 7) (cv$Num 9)))
                           (cv$Pair (cv_stack_alloc_word_gen_gc_move_bitmap_code cv_aw cv_conf)
                              (cv$Pair (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 0) (cv$Num 9)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv_sub (cv_asm_arch_width_bits cv_aw) (cv$Num 1)))))))))
                                       (cv$Num 0))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 7) (cv.Num 9)))
                  (cv.Pair (cv_stack_alloc_word_gen_gc_move_bitmap_code cv_aw cv_conf)
                    (cv.Pair (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 0) (cv.Num 9)))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 1) (cv_sub (cv_asm_arch_width_bits cv_aw) (cv.Num 1)))))))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 0) (cv$Num 9))))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                 (cv$Pair (cv_stack_alloc_word_gen_gc_move_bitmaps_code cv_aw cv_conf)
                                    (cv$Pair (cv$Pair (cv$Num 28) (cv$Pair (cv$Num 9) (cv$Num 8))) (cv$Num 0)))))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) (cv.Num 9))))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                      (cv.Pair (cv_stack_alloc_word_gen_gc_move_bitmaps_code cv_aw cv_conf)
                        (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8))) (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

end backend_word_cv
