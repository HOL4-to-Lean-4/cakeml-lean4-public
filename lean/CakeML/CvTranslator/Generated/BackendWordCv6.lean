import CakeML.CvTranslator.Generated.BackendWordCv5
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


/- HOL4: ∀cv_c.
    cv_data_to_word_Equal1_code cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))))
                              (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))))) (cv$Num 0))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 6)))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 0))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv_list_insert
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0))))) (cv$Num 0))
                                             (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 20) (cv$Num 2))))))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 15)
                                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Num 0)))))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_asm_arch_bytes
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))) (cv$Num 0)))))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 6)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_asm_arch_bytes
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c))) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 20))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0)))))
                                                               (cv$Num 0)))))))))))))))))))) -/
def cv_data_to_word_Equal1_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))))
                    (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                (cv.Num 0))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 6)))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 0))
                          (cv.Pair
                            (cv.Pair
                              (cv_list_insert
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Num 0)))))
                                (cv.Num 0))
                              (cv.Num 0))
                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 20) (cv.Num 2))))))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Num 0)))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0)))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 6)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_asm_arch_bytes
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                    cv_c)))
                                              (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 20))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Num 0)))))
                                          (cv.Num 0))))))))))))))))))))

/- HOL4: ∀cv.
    cv_data_to_word_Div_code cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Num 10))))
         (cv$Pair (cv$Num 8)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0)))))
                     (cv$Num 0)))))) -/
def cv_data_to_word_Div_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 10))))
      (HOL.cv.Pair (HOL.cv.Num 8)
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 12))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 0)))))
              (HOL.cv.Num 0))))))

/- HOL4: ∀cv_c cv_parts.
    cv_data_to_word_const_parts_to_words cv_c cv_parts =
    cv_data_to_word_parts_to_words cv_c (cv$Num 0) (cv$Num 0) cv_parts (cv$Num 0) -/
def cv_data_to_word_const_parts_to_words (cv_c : cv) (cv_parts : cv) : cv :=
  cv_data_to_word_parts_to_words cv_c (cv.Num 0) (cv.Num 0) cv_parts (cv.Num 0)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Add cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 6)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 3)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 8)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                      (cv$Pair
                                                         (cv_data_to_word_adjust_sets
                                                            (cv_data_to_word_get_names cv_names))
                                                         (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                                   (cv$Pair
                                                      (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                         (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                      (cv$Num 0)))))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1)) (cv$Num 0))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Add (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 6)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 3)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0))))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                    (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                                  (cv.Pair
                                    (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                      (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                    (cv.Num 0)))))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1)) (cv.Num 0))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_ev cv_c cv_secn cv_l cv_dest cv_names cv_arg.
    cv_data_to_word_assign_AllocThunk cv_ev cv_c cv_secn cv_l cv_dest cv_names cv_arg =
    (let
       cv0 = cv_if (cv_lt (cv$Num 0) cv_ev) (cv$Num 6) (cv$Num 14);
       cv1 = cv_data_to_word_encode_header cv_c cv0 (cv$Num 1)
     in
       cv_if (cv_ispair cv1)
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv_mul (cv$Num 2)
                                          (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                    (cv$Num 0)))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv_mul (cv$Num 2)
                                                (cv_asm_arch_bytes
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                          (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 1))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv1))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv_data_to_word_StoreEach cv_c (cv$Num 1)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_arg) (cv$Num 0))) (cv$Num 0))
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                              (cv$Num 0)))))
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv_sub (cv_data_to_word_shift_length cv_c)
                                                                        (cv_asm_arch_shift
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c)))))))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))))))))))))
            cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_AllocThunk (cv_ev : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_arg : cv) : cv :=
  let cv0 := cv_if (cv_lt (cv.Num 0) cv_ev) (cv.Num 6) (cv.Num 14);
  let cv1 := cv_data_to_word_encode_header cv_c cv0 (cv.Num 1);
  cv_if (cv_ispair cv1)
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_mul (cv.Num 2)
                          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                      (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_mul (cv.Num 2)
                              (cv_asm_arch_bytes
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv1))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv_data_to_word_StoreEach cv_c (cv.Num 1)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_arg) (cv.Num 0))) (cv.Num 0))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                                          (cv.Pair (cv.Num 0)
                                            (cv_sub (cv_data_to_word_shift_length cv_c)
                                              (cv_asm_arch_shift
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                  cv_c)))))))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))))))))))))
      cv_l)
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_l cv_dest cv_v1.
    cv_data_to_word_assign_BoolNot cv_l cv_dest cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0))))))) cv_l -/
def cv_data_to_word_assign_BoolNot (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
    cv_l

/- HOL4: ∀cv_l cv_dest cv_test cv_v1 cv_v2.
    cv_data_to_word_assign_BoolTest cv_l cv_dest cv_test cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 10)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv_data_to_word_adjust_var cv_v1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_v2))
                  (cv$Pair
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))
      cv_l -/
def cv_data_to_word_assign_BoolTest (cv_l : cv) (cv_dest : cv) (cv_test : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 10)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv_data_to_word_adjust_var cv_v1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_v2))
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
              (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_BoundsCheckArray cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (let
                     cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                     cv1 = cv$Pair (cv$Num 3) cv0;
                     cv2 =
                       cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                         (cv_data_to_word_recordtype.config.seldef.len_size cv_c)
                   in
                     cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv_data_to_word_ShiftVar
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv$Num 3) (cv_data_to_word_adjust_var cv_v2) (cv$Num 1))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))
      cv_l -/
def cv_data_to_word_assign_BoundsCheckArray (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
            let cv1 := cv.Pair (cv.Num 3) cv0;
            let cv2 :=
              cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
            cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (cv.Num 3) (cv_data_to_word_adjust_var cv_v2) (cv.Num 1))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_BoundsCheckBit cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (let
                     cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                     cv1 = cv$Pair (cv$Num 3) cv0;
                     cv2 = cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
                     cv3 =
                       cv_sub
                         (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv_data_to_word_recordtype.config.seldef.len_size cv_c)) cv2
                   in
                     cv$Pair (cv$Num 5)
                       (cv$Pair (cv$Num 0)
                          (cv$Pair
                             (cv$Pair (cv$Num 4)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv3))))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 0)
                                            (cv_asm_arch_bytes
                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0)))))
                             (cv$Pair (cv$Num 0) (cv$Num 3)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv_data_to_word_ShiftVar
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv$Num 3) (cv_data_to_word_adjust_var cv_v2) (cv$Num 1))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))
      cv_l -/
def cv_data_to_word_assign_BoundsCheckBit (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
            let cv1 := cv.Pair (cv.Num 3) cv0;
            let cv2 := cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
            let cv3 :=
              cv_sub
                (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                cv2;
            cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv3))))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                          (cv.Num 0)))))
                  (cv.Pair (cv.Num 0) (cv.Num 3)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (cv.Num 3) (cv_data_to_word_adjust_var cv_v2) (cv.Num 1))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_BoundsCheckBlock cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (let
                                    cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                                    cv1 = cv$Pair (cv$Num 3) cv0;
                                    cv2 =
                                      cv_sub
                                        (cv_asm_arch_width_bits
                                           (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                        (cv_data_to_word_recordtype.config.seldef.len_size cv_c)
                                  in
                                    cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)))))))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv_data_to_word_ShiftVar
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv$Num 3) (cv_data_to_word_adjust_var cv_v2) (cv$Num 1))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))
      cv_l -/
def cv_data_to_word_assign_BoundsCheckBlock (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_data_to_word_adjust_var cv_v1)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                      let cv1 := cv.Pair (cv.Num 3) cv0;
                      let cv2 :=
                        cv_sub
                          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
                      cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)))))))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (cv.Num 3) (cv_data_to_word_adjust_var cv_v2) (cv.Num 1))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_leq cv_v1 cv_v2.
    cv_data_to_word_assign_BoundsCheckByte cv_c cv_secn cv_l cv_dest cv_names cv_leq cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (let
                     cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                     cv1 = cv$Pair (cv$Num 3) cv0;
                     cv2 = cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
                     cv3 =
                       cv_sub
                         (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv_data_to_word_recordtype.config.seldef.len_size cv_c)) cv2
                   in
                     cv$Pair (cv$Num 4)
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv3))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv_data_to_word_ShiftVar
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv$Num 3) (cv_data_to_word_adjust_var cv_v2) (cv$Num 1))))
                  (cv_if cv_leq
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))))
      cv_l -/
def cv_data_to_word_assign_BoundsCheckByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_leq : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
            let cv1 := cv.Pair (cv.Num 3) cv0;
            let cv2 := cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
            let cv3 :=
              cv_sub
                (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                cv2;
            cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv3))))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (cv.Num 3) (cv_data_to_word_adjust_var cv_v2) (cv.Num 1))))
            (cv_if cv_leq
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_ps.
    cv_data_to_word_assign_Build cv_c cv_secn cv_l cv_dest cv_names cv_ps =
    (let
       cv0 = cv_data_to_word_const_parts_to_words cv_c cv_ps
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv$Pair
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))
                                          (cv$Pair (cv$Num 0)
                                             (cv_sub (cv_data_to_word_shift_length cv_c)
                                                (cv_asm_arch_shift
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))))
                           (cv_data_to_word_StoreAnyConsts (cv_data_to_word_adjust_var cv_dest) (cv$Num 1) (cv$Num 3)
                              (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))))))) cv_l) (cv$Num 0))
         (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_Build (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_ps : cv) : cv :=
  let cv0 := cv_data_to_word_const_parts_to_words cv_c cv_ps;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                          (cv.Pair (cv.Num 0)
                            (cv_sub (cv_data_to_word_shift_length cv_c)
                              (cv_asm_arch_shift
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))))
                (cv_data_to_word_StoreAnyConsts (cv_data_to_word_adjust_var cv_dest) (cv.Num 1) (cv.Num 3)
                  (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0)))))))
        cv_l)
      (cv.Num 0))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_ConfigGC cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
               (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names)))
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 12)
                           (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
                                 (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names)))
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))
      cv_l -/
def cv_data_to_word_assign_ConfigGC (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv_data_to_word_SilentFFI cv_c (cv.Num 3) (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names)))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 12)
                  (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv_data_to_word_SilentFFI cv_c (cv.Num 3)
                      (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names)))
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_l cv_dest cv_tag cv_args.
    cv_data_to_word_assign_Cons cv_c cv_l cv_dest cv_tag cv_args =
    cv_if (cv_if (cv_eq cv_args (cv$Num 0)) (cv_sub (cv$Num 1) (cv_backend_common_is_exn_tag cv_tag)) (cv$Num 0))
      (cv_if
         (cv_lt cv_tag
            (cv_div
               (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
               (cv$Num 4)))
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv_mul (cv$Num 2) cv_tag)))) cv_l)
         (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
      (let
         cv0 = cv_data_to_word_encode_header cv_c (cv_mul (cv$Num 4) cv_tag) (cv_LENGTH cv_args)
       in
         cv_if (cv_ispair cv0)
           (cv$Pair
              (cv$Pair (cv$Num 9)
                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
                    (cv$Pair (cv$Num 9)
                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv0))))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair
                                (cv_data_to_word_StoreEach cv_c (cv$Num 1) (cv$Pair (cv$Num 3) (cv_adjust_vars cv_args))
                                   (cv$Num 0))
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 3)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 5)
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 4)
                                                                 (cv$Pair (cv$Num 1)
                                                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                          (cv$Num 0)))))
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv_sub (cv_data_to_word_shift_length cv_c)
                                                                    (cv_asm_arch_shift
                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c)))))))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_data_to_word_get_lowerbits cv_c
                                                              (cv_data_to_word_ptr_bits cv_c cv_tag (cv_LENGTH cv_args))))
                                                        (cv$Num 0)))))))
                                      (cv$Pair (cv$Num 5)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_mul
                                                              (cv_asm_arch_bytes
                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                    cv_c)) (cv_add (cv_LENGTH cv_args) (cv$Num 1))))
                                                        (cv$Num 0))))))))))))))) cv_l)
           (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_Cons (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_tag : cv) (cv_args : cv) : cv :=
  cv_if (cv_if (cv_eq cv_args (cv.Num 0)) (cv_sub (cv.Num 1) (cv_backend_common_is_exn_tag cv_tag)) (cv.Num 0))
    (cv_if
      (cv_lt cv_tag
        (cv_div
          (cv_exp (cv.Num 2)
            (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
          (cv.Num 4)))
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv_mul (cv.Num 2) cv_tag))))
        cv_l)
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
    (let cv0 := cv_data_to_word_encode_header cv_c (cv_mul (cv.Num 4) cv_tag) (cv_LENGTH cv_args);
    cv_if (cv_ispair cv0)
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv0))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv_data_to_word_StoreEach cv_c (cv.Num 1) (cv.Pair (cv.Num 3) (cv_adjust_vars cv_args)) (cv.Num 0))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                                        (cv.Pair (cv.Num 0)
                                          (cv_sub (cv_data_to_word_shift_length cv_c)
                                            (cv_asm_arch_shift
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                cv_c)))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_data_to_word_get_lowerbits cv_c
                                        (cv_data_to_word_ptr_bits cv_c cv_tag (cv_LENGTH cv_args))))
                                    (cv.Num 0)))))))
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_mul
                                        (cv_asm_arch_bytes
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                        (cv_add (cv_LENGTH cv_args) (cv.Num 1))))
                                    (cv.Num 0)))))))))))))))
        cv_l)
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_args.
    cv_data_to_word_assign_ConsExtend cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_args =
    cv_if (cv_ispair cv_args)
      (cv_if (cv_ispair (cv_snd cv_args))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
               (let
                  cv0 = cv_data_to_word_encode_header cv_c (cv_mul (cv$Num 4) cv_tag) (cv$Num 0)
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 =
                         cv_min (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                           (cv_div
                              (cv_exp (cv$Num 2)
                                 (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv$Num 16));
                       cv2 =
                         cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                                 (cv$Pair (cv$Num 0)
                                    (cv_sub
                                       (cv_sub
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                          (cv_data_to_word_recordtype.config.seldef.len_size cv_c)) (cv$Num 1)))))
                     in
                       cv$Pair
                         (cv$Pair (cv$Num 9)
                            (cv$Pair
                               (cv_data_to_word_BignumHalt
                                  (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                               (cv$Pair (cv$Num 9)
                                  (cv$Pair
                                     (cv$Pair (cv$Num 3)
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv$Num 1)
                                              (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))))
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair
                                           (cv_data_to_word_AllocVar cv_c cv1
                                              (cv_list_insert cv_args (cv_data_to_word_get_names cv_names)))
                                           (cv$Pair (cv$Num 9)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 3)
                                                    (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
                                                 (cv$Pair (cv$Num 9)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 3)
                                                          (cv$Pair (cv$Num 5)
                                                             (cv$Pair (cv$Num 4)
                                                                (cv$Pair (cv$Num 3)
                                                                   (cv$Pair cv2
                                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv0))
                                                                         (cv$Num 0)))))))
                                                       (cv$Pair (cv$Num 9)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 3)
                                                                (cv$Pair (cv$Num 7)
                                                                   (cv$Pair (cv$Num 5)
                                                                      (cv$Pair (cv$Num 1)
                                                                         (cv$Pair
                                                                            (cv$Pair (cv$Num 1)
                                                                               (cv_data_to_word_adjust_var
                                                                                  (cv_fst
                                                                                     (cv_snd (cv_snd (cv_snd cv_args))))))
                                                                            (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                                             (cv$Pair (cv$Num 9)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 3)
                                                                      (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 0) cv_tag)))
                                                                   (cv$Pair (cv$Num 9)
                                                                      (cv$Pair
                                                                         (cv_data_to_word_StoreEach cv_c (cv$Num 1)
                                                                            (cv$Pair (cv$Num 5)
                                                                               (cv_adjust_vars
                                                                                  (cv_snd
                                                                                     (cv_snd (cv_snd (cv_snd cv_args))))))
                                                                            (cv$Num 0))
                                                                         (cv$Pair (cv$Num 9)
                                                                            (cv$Pair
                                                                               (cv_data_to_word_Make_ptr_bits_code cv_c
                                                                                  (cv$Num 9) (cv$Num 7) (cv$Num 3))
                                                                               (cv$Pair (cv$Num 9)
                                                                                  (cv$Pair
                                                                                     (cv$Pair (cv$Num 5)
                                                                                        (cv$Pair (cv$Num 0)
                                                                                           (cv$Pair (cv$Num 4)
                                                                                              (cv$Pair (cv$Num 0)
                                                                                                 (cv$Pair
                                                                                                    (cv$Pair (cv$Num 1)
                                                                                                       (cv$Num 1))
                                                                                                    (cv$Pair
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 0)
                                                                                                          (cv_asm_arch_bytes
                                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                cv_c)))
                                                                                                       (cv$Pair
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 5)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   0)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         1)
                                                                                                                      (cv$Num
                                                                                                                         7))
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         0)
                                                                                                                      (cv_asm_arch_shift
                                                                                                                         (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                            cv_c))))))
                                                                                                          (cv$Num 0))))))))
                                                                                     (cv$Pair (cv$Num 9)
                                                                                        (cv$Pair
                                                                                           (cv$Pair (cv$Num 3)
                                                                                              (cv$Pair (cv$Num 15)
                                                                                                 (cv$Pair (cv$Num 1)
                                                                                                    (cv_data_to_word_adjust_var
                                                                                                       (cv_fst
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                cv_args)))))))
                                                                                           (cv$Pair (cv$Num 9)
                                                                                              (cv$Pair
                                                                                                 (cv$Pair (cv$Num 3)
                                                                                                    (cv$Pair (cv$Num 13)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 4)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 0)
                                                                                                             (cv$Pair
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      1)
                                                                                                                   (cv$Num
                                                                                                                      1))
                                                                                                                (cv$Pair
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         0)
                                                                                                                      (cv_mul
                                                                                                                         (cv_asm_arch_bytes
                                                                                                                            (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                               cv_c))
                                                                                                                         (cv_add
                                                                                                                            (cv_LENGTH
                                                                                                                               (cv_snd
                                                                                                                                  (cv_snd
                                                                                                                                     (cv_snd
                                                                                                                                        (cv_snd
                                                                                                                                           cv_args)))))
                                                                                                                            (cv$Num
                                                                                                                               1))))
                                                                                                                   (cv$Num
                                                                                                                      0)))))))
                                                                                                 (cv$Pair (cv$Num 9)
                                                                                                    (cv$Pair
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 3)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 11)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   4)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      0)
                                                                                                                   (cv$Pair
                                                                                                                      (cv_data_to_word_real_addr
                                                                                                                         cv_c
                                                                                                                         (cv_data_to_word_adjust_var
                                                                                                                            (cv_fst
                                                                                                                               cv_args)))
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               0)
                                                                                                                            (cv_asm_arch_bytes
                                                                                                                               (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                  cv_c)))
                                                                                                                         (cv$Pair
                                                                                                                            (cv_data_to_word_ShiftVar
                                                                                                                               (cv_asm_arch_width_bits
                                                                                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                     cv_c))
                                                                                                                               (cv$Num
                                                                                                                                  0)
                                                                                                                               (cv_data_to_word_adjust_var
                                                                                                                                  (cv_fst
                                                                                                                                     (cv_snd
                                                                                                                                        cv_args)))
                                                                                                                               (cv_sub
                                                                                                                                  (cv_asm_arch_shift
                                                                                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                        cv_c))
                                                                                                                                  (cv$Num
                                                                                                                                     1)))
                                                                                                                            (cv$Num
                                                                                                                               0))))))))
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 10)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 3)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   15)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         0)
                                                                                                                      (cv$Num
                                                                                                                         15))
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            3)
                                                                                                                         (cv$Pair
                                                                                                                            (cv_data_to_word_adjust_var
                                                                                                                               cv_dest)
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Num
                                                                                                                                  1)
                                                                                                                               (cv$Num
                                                                                                                                  3))))
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            7)
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               8)
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Pair
                                                                                                                                  (cv$Num
                                                                                                                                     1)
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv_data_to_word_adjust_var
                                                                                                                                           cv_dest)
                                                                                                                                        (cv$Num
                                                                                                                                           0))
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv_data_to_word_adjust_sets
                                                                                                                                           (cv_data_to_word_get_names
                                                                                                                                              cv_names))
                                                                                                                                        (cv$Pair
                                                                                                                                           (cv$Num
                                                                                                                                              0)
                                                                                                                                           (cv$Pair
                                                                                                                                              cv_secn
                                                                                                                                              cv_l)))))
                                                                                                                               (cv$Pair
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Num
                                                                                                                                        1)
                                                                                                                                     (cv$Num
                                                                                                                                        24))
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv$Num
                                                                                                                                           15)
                                                                                                                                        (cv$Pair
                                                                                                                                           (cv$Num
                                                                                                                                              11)
                                                                                                                                           (cv$Pair
                                                                                                                                              (cv$Num
                                                                                                                                                 13)
                                                                                                                                              (cv$Pair
                                                                                                                                                 (cv$Num
                                                                                                                                                    3)
                                                                                                                                                 (cv$Num
                                                                                                                                                    0)))))
                                                                                                                                     (cv$Num
                                                                                                                                        0)))))))))))))))))))))))))))))))))))))
                         (cv_add cv_l (cv$Num 1))) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
               (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
      (cv$Pair (cv$Num 0) cv_l) -/
def cv_data_to_word_assign_ConsExtend (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_tag : cv) (cv_args : cv) : cv :=
  cv_if (cv_ispair cv_args)
    (cv_if (cv_ispair (cv_snd cv_args))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
          (let cv0 := cv_data_to_word_encode_header cv_c (cv_mul (cv.Num 4) cv_tag) (cv.Num 0);
          cv_if (cv_ispair cv0)
            (let cv1 :=
              cv_min (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                (cv_div
                  (cv_exp (cv.Num 2)
                    (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                  (cv.Num 16));
            let cv2 :=
              cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                    (cv.Pair (cv.Num 0)
                      (cv_sub
                        (cv_sub
                          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                        (cv.Num 1)))));
            cv.Pair
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1)
                            (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv_data_to_word_AllocVar cv_c cv1
                            (cv_list_insert cv_args (cv_data_to_word_get_names cv_names)))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair cv2 (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv0)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 7)
                                          (cv.Pair (cv.Num 5)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv_data_to_word_adjust_var
                                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                                                (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) cv_tag)))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv_data_to_word_StoreEach cv_c (cv.Num 1)
                                                (cv.Pair (cv.Num 5)
                                                  (cv_adjust_vars (cv_snd (cv_snd (cv_snd (cv_snd cv_args))))))
                                                (cv.Num 0))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv_data_to_word_Make_ptr_bits_code cv_c (cv.Num 9) (cv.Num 7)
                                                    (cv.Num 3))
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 5)
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair (cv.Num 4)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv_asm_arch_bytes
                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c)))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 5)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7))
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv_asm_arch_shift
                                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                cv_c))))))
                                                                    (cv.Num 0))))))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 15)
                                                              (cv.Pair (cv.Num 1)
                                                                (cv_data_to_word_adjust_var
                                                                  (cv_fst (cv_snd (cv_snd cv_args)))))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair (cv.Num 13)
                                                                  (cv.Pair (cv.Num 4)
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv_mul
                                                                              (cv_asm_arch_bytes
                                                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                  cv_c))
                                                                              (cv_add
                                                                                (cv_LENGTH
                                                                                  (cv_snd
                                                                                    (cv_snd (cv_snd (cv_snd cv_args)))))
                                                                                (cv.Num 1))))
                                                                          (cv.Num 0)))))))
                                                              (cv.Pair (cv.Num 9)
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Num 11)
                                                                      (cv.Pair (cv.Num 4)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair
                                                                            (cv_data_to_word_real_addr cv_c
                                                                              (cv_data_to_word_adjust_var
                                                                                (cv_fst cv_args)))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv_asm_arch_bytes
                                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                    cv_c)))
                                                                              (cv.Pair
                                                                                (cv_data_to_word_ShiftVar
                                                                                  (cv_asm_arch_width_bits
                                                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                      cv_c))
                                                                                  (cv.Num 0)
                                                                                  (cv_data_to_word_adjust_var
                                                                                    (cv_fst (cv_snd cv_args)))
                                                                                  (cv_sub
                                                                                    (cv_asm_arch_shift
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv_c))
                                                                                    (cv.Num 1)))
                                                                                (cv.Num 0))))))))
                                                                  (cv.Pair (cv.Num 10)
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 15)
                                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 15))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair
                                                                                (cv_data_to_word_adjust_var cv_dest)
                                                                                (cv.Pair (cv.Num 1) (cv.Num 3))))
                                                                            (cv.Pair (cv.Num 7)
                                                                              (cv.Pair (cv.Num 8)
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair
                                                                                      (cv.Pair
                                                                                        (cv_data_to_word_adjust_var
                                                                                          cv_dest)
                                                                                        (cv.Num 0))
                                                                                      (cv.Pair
                                                                                        (cv_data_to_word_adjust_sets
                                                                                          (cv_data_to_word_get_names
                                                                                            cv_names))
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair cv_secn cv_l)))))
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 1) (cv.Num 24))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 15)
                                                                                        (cv.Pair (cv.Num 11)
                                                                                          (cv.Pair (cv.Num 13)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Num 0)))))
                                                                                      (cv.Num
                                                                                        0)))))))))))))))))))))))))))))))))))))
              (cv_add cv_l (cv.Num 1)))
            (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
          (cv.Pair (cv.Num 0) cv_l))
        (cv.Pair (cv.Num 0) cv_l))
      (cv.Pair (cv.Num 0) cv_l))
    (cv.Pair (cv.Num 0) cv_l)

/- HOL4: ∀cv_i cv_l cv_dest.
    cv_data_to_word_assign_Const cv_i cv_l cv_dest =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv_int_mul (cv$Num 2) cv_i)))) cv_l -/
def cv_data_to_word_assign_Const (cv_i : cv) (cv_l : cv) (cv_dest : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv_int_mul (cv.Num 2) cv_i))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_args.
    cv_data_to_word_assign_CopyByte cv_c cv_secn cv_l cv_dest cv_names cv_args =
    cv_if (cv_ispair cv_args)
      (cv_if (cv_ispair (cv_snd cv_args))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))) (cv$Pair (cv$Num 0) cv_l)
                     (cv$Pair
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                                       (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                          (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 25))
                                    (cv$Pair
                                       (cv$Pair (cv_data_to_word_adjust_var (cv_fst cv_args))
                                          (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args)))
                                             (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                                                (cv$Pair
                                                   (cv_data_to_word_adjust_var
                                                      (cv_fst (cv_snd (cv_snd (cv_snd cv_args)))))
                                                   (cv$Pair
                                                      (cv_data_to_word_adjust_var
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_args))))))
                                                      (cv$Num 0)))))) (cv$Num 0)))))) (cv_add cv_l (cv$Num 1))))
                  (cv$Pair (cv$Num 0) cv_l))
               (cv$Pair
                  (cv$Pair (cv$Num 7)
                     (cv$Pair (cv$Num 8)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                                 (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                    (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 28))
                              (cv$Pair
                                 (cv$Pair (cv_data_to_word_adjust_var (cv_fst cv_args))
                                    (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args)))
                                       (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                                          (cv$Num 0)))) (cv$Num 0)))))) (cv_add cv_l (cv$Num 1))))
            (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l) -/
def cv_data_to_word_assign_CopyByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_args : cv) : cv :=
  cv_if (cv_ispair cv_args)
    (cv_if (cv_ispair (cv_snd cv_args))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))) (cv.Pair (cv.Num 0) cv_l)
              (cv.Pair
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                          (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                            (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 25))
                        (cv.Pair
                          (cv.Pair (cv_data_to_word_adjust_var (cv_fst cv_args))
                            (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args)))
                              (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                                (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args)))))
                                  (cv.Pair
                                    (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_args))))))
                                    (cv.Num 0))))))
                          (cv.Num 0))))))
                (cv_add cv_l (cv.Num 1))))
            (cv.Pair (cv.Num 0) cv_l))
          (cv.Pair
            (cv.Pair (cv.Num 7)
              (cv.Pair (cv.Num 8)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                      (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 28))
                    (cv.Pair
                      (cv.Pair (cv_data_to_word_adjust_var (cv_fst cv_args))
                        (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args)))
                          (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args)))) (cv.Num 0))))
                      (cv.Num 0))))))
            (cv_add cv_l (cv.Num 1))))
        (cv.Pair (cv.Num 0) cv_l))
      (cv.Pair (cv.Num 0) cv_l))
    (cv.Pair (cv.Num 0) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_args.
    cv_data_to_word_assign_CopyWord cv_c cv_secn cv_l cv_dest cv_names cv_args =
    cv_if (cv_ispair cv_args)
      (cv_if (cv_ispair (cv_snd cv_args))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))) (cv$Pair (cv$Num 0) cv_l)
                     (cv$Pair
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair
                                             (cv_data_to_word_real_addr cv_c
                                                (cv_data_to_word_adjust_var (cv_fst cv_args)))
                                             (cv$Pair
                                                (cv_data_to_word_real_offset cv_c
                                                   (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args)))) (cv$Num 0)))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv_data_to_word_real_addr cv_c
                                                      (cv_data_to_word_adjust_var
                                                         (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                                                   (cv$Pair
                                                      (cv_data_to_word_real_offset cv_c
                                                         (cv_data_to_word_adjust_var
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))))
                                                      (cv$Num 0)))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                                                         (cv$Pair
                                                            (cv_data_to_word_adjust_sets
                                                               (cv_data_to_word_get_names cv_names))
                                                            (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 41))
                                                      (cv$Pair
                                                         (cv$Pair
                                                            (cv_data_to_word_adjust_var
                                                               (cv_fst (cv_snd (cv_snd cv_args))))
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Num 0)))))
                                                         (cv$Num 0)))))))))))) (cv_add cv_l (cv$Num 1))))
                  (cv$Pair (cv$Num 0) cv_l))
               (let
                  cv0 = cv_data_to_word_encode_header cv_c (cv$Num 0) (cv$Num 0)
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 =
                         cv_min (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                           (cv_div
                              (cv_exp (cv$Num 2)
                                 (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv$Num 16))
                     in
                       cv$Pair
                         (cv$Pair (cv$Num 10)
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                     (cv$Pair
                                        (cv$Pair (cv$Num 3)
                                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair
                                              (cv_data_to_word_BignumHalt
                                                 (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args)))))
                                              (cv$Pair (cv$Num 9)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 3)
                                                       (cv$Pair (cv$Num 1)
                                                          (cv$Pair (cv$Num 1)
                                                             (cv_data_to_word_adjust_var
                                                                (cv_fst (cv_snd (cv_snd cv_args)))))))
                                                    (cv$Pair (cv$Num 9)
                                                       (cv$Pair
                                                          (cv_data_to_word_AllocVar cv_c cv1
                                                             (cv_list_insert cv_args
                                                                (cv_data_to_word_get_names cv_names)))
                                                          (cv$Pair (cv$Num 9)
                                                             (cv$Pair
                                                                (cv$Pair (cv$Num 3)
                                                                   (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
                                                                (cv$Pair (cv$Num 9)
                                                                   (cv$Pair
                                                                      (cv$Pair (cv$Num 3)
                                                                         (cv$Pair (cv$Num 5)
                                                                            (cv$Pair (cv$Num 4)
                                                                               (cv$Pair (cv$Num 3)
                                                                                  (cv$Pair
                                                                                     (cv$Pair (cv$Num 0) (cv_snd cv0))
                                                                                     (cv$Pair
                                                                                        (cv$Pair (cv$Num 5)
                                                                                           (cv$Pair (cv$Num 0)
                                                                                              (cv$Pair
                                                                                                 (cv$Pair (cv$Num 1)
                                                                                                    (cv_data_to_word_adjust_var
                                                                                                       (cv_fst
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                cv_args)))))
                                                                                                 (cv$Pair (cv$Num 0)
                                                                                                    (cv_sub
                                                                                                       (cv_sub
                                                                                                          (cv_asm_arch_width_bits
                                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                cv_c))
                                                                                                          (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                             cv_c))
                                                                                                       (cv$Num 1))))))
                                                                                        (cv$Num 0)))))))
                                                                      (cv$Pair (cv$Num 9)
                                                                         (cv$Pair
                                                                            (cv$Pair (cv$Num 6)
                                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                                  (cv$Num 5)))
                                                                            (cv$Pair (cv$Num 9)
                                                                               (cv$Pair
                                                                                  (cv$Pair (cv$Num 3)
                                                                                     (cv$Pair (cv$Num 7)
                                                                                        (cv$Pair (cv$Num 5)
                                                                                           (cv$Pair (cv$Num 1)
                                                                                              (cv$Pair
                                                                                                 (cv$Pair (cv$Num 1)
                                                                                                    (cv_data_to_word_adjust_var
                                                                                                       (cv_fst
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                cv_args)))))
                                                                                                 (cv$Pair (cv$Num 0)
                                                                                                    (cv$Num 1)))))))
                                                                                  (cv$Pair (cv$Num 9)
                                                                                     (cv$Pair
                                                                                        (cv$Pair (cv$Num 3)
                                                                                           (cv$Pair (cv$Num 9)
                                                                                              (cv$Pair (cv$Num 0)
                                                                                                 (cv$Num 0))))
                                                                                        (cv$Pair (cv$Num 9)
                                                                                           (cv$Pair
                                                                                              (cv_data_to_word_Make_ptr_bits_code
                                                                                                 cv_c (cv$Num 9)
                                                                                                 (cv$Num 7) (cv$Num 3))
                                                                                              (cv$Pair (cv$Num 9)
                                                                                                 (cv$Pair
                                                                                                    (cv$Pair (cv$Num 3)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 13)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 4)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   0)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         1)
                                                                                                                      (cv$Num
                                                                                                                         1))
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            0)
                                                                                                                         (cv_asm_arch_bytes
                                                                                                                            (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                               cv_c)))
                                                                                                                      (cv$Num
                                                                                                                         0)))))))
                                                                                                    (cv$Pair (cv$Num 9)
                                                                                                       (cv$Pair
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 5)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   0)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      4)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         0)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               1)
                                                                                                                            (cv$Num
                                                                                                                               13))
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Num
                                                                                                                                  5)
                                                                                                                               (cv$Pair
                                                                                                                                  (cv$Num
                                                                                                                                     0)
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv$Num
                                                                                                                                           1)
                                                                                                                                        (cv$Num
                                                                                                                                           7))
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv$Num
                                                                                                                                           0)
                                                                                                                                        (cv_asm_arch_shift
                                                                                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                              cv_c))))))
                                                                                                                            (cv$Num
                                                                                                                               0)))))))
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 9)
                                                                                                             (cv$Pair
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      3)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         11)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            4)
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               0)
                                                                                                                            (cv$Pair
                                                                                                                               (cv_data_to_word_real_addr
                                                                                                                                  cv_c
                                                                                                                                  (cv_data_to_word_adjust_var
                                                                                                                                     (cv_fst
                                                                                                                                        cv_args)))
                                                                                                                               (cv$Pair
                                                                                                                                  (cv_data_to_word_real_offset
                                                                                                                                     cv_c
                                                                                                                                     (cv_data_to_word_adjust_var
                                                                                                                                        (cv_fst
                                                                                                                                           (cv_snd
                                                                                                                                              cv_args))))
                                                                                                                                  (cv$Num
                                                                                                                                     0)))))))
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      7)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         8)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               1)
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Pair
                                                                                                                                  (cv_data_to_word_adjust_var
                                                                                                                                     cv_dest)
                                                                                                                                  (cv$Num
                                                                                                                                     0))
                                                                                                                               (cv$Pair
                                                                                                                                  (cv_data_to_word_adjust_sets
                                                                                                                                     (cv_data_to_word_get_names
                                                                                                                                        cv_names))
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Num
                                                                                                                                        0)
                                                                                                                                     (cv$Pair
                                                                                                                                        cv_secn
                                                                                                                                        cv_l)))))
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Num
                                                                                                                                  1)
                                                                                                                               (cv$Num
                                                                                                                                  41))
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Pair
                                                                                                                                  (cv_data_to_word_adjust_var
                                                                                                                                     (cv_fst
                                                                                                                                        (cv_snd
                                                                                                                                           (cv_snd
                                                                                                                                              cv_args))))
                                                                                                                                  (cv$Pair
                                                                                                                                     (cv$Num
                                                                                                                                        11)
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv$Num
                                                                                                                                           13)
                                                                                                                                        (cv$Pair
                                                                                                                                           (cv$Num
                                                                                                                                              3)
                                                                                                                                           (cv$Num
                                                                                                                                              0)))))
                                                                                                                               (cv$Num
                                                                                                                                  0)))))))))))))))))))))))))))))))))))
                         (cv_add cv_l (cv$Num 1))) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)))
            (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l) -/
def cv_data_to_word_assign_CopyWord (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_args : cv) : cv :=
  cv_if (cv_ispair cv_args)
    (cv_if (cv_ispair (cv_snd cv_args))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))) (cv.Pair (cv.Num 0) cv_l)
              (cv.Pair
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var (cv_fst cv_args)))
                              (cv.Pair
                                (cv_data_to_word_real_offset cv_c
                                  (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_args))))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair
                                  (cv_data_to_word_real_addr cv_c
                                    (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                                  (cv.Pair
                                    (cv_data_to_word_real_offset cv_c
                                      (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))))
                                    (cv.Num 0)))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 0))))
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                                      (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 41))
                                    (cv.Pair
                                      (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 0)))))
                                      (cv.Num 0))))))))))))
                (cv_add cv_l (cv.Num 1))))
            (cv.Pair (cv.Num 0) cv_l))
          (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 0) (cv.Num 0);
          cv_if (cv_ispair cv0)
            (let cv1 :=
              cv_min (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                (cv_div
                  (cv_exp (cv.Num 2)
                    (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                  (cv.Num 16));
            cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args))))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args)))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 1)
                                      (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd cv_args)))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv_data_to_word_AllocVar cv_c cv1
                                      (cv_list_insert cv_args (cv_data_to_word_get_names cv_names)))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 5)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv0))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 5)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv_data_to_word_adjust_var
                                                                  (cv_fst (cv_snd (cv_snd cv_args)))))
                                                              (cv.Pair (cv.Num 0)
                                                                (cv_sub
                                                                  (cv_sub
                                                                    (cv_asm_arch_width_bits
                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))
                                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                      cv_c))
                                                                  (cv.Num 1))))))
                                                        (cv.Num 0)))))))
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 6)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 5)))
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 7)
                                                        (cv.Pair (cv.Num 5)
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv_data_to_word_adjust_var
                                                                  (cv_fst (cv_snd (cv_snd cv_args)))))
                                                              (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv_data_to_word_Make_ptr_bits_code cv_c (cv.Num 9)
                                                              (cv.Num 7) (cv.Num 3))
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 13)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv_asm_arch_bytes
                                                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                  cv_c)))
                                                                            (cv.Num 0)))))))
                                                                (cv.Pair (cv.Num 9)
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 5)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 4)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 5)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1) (cv.Num 7))
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv_asm_arch_shift
                                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                            cv_c))))))
                                                                                (cv.Num 0)))))))
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 11)
                                                                            (cv.Pair (cv.Num 4)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair
                                                                                  (cv_data_to_word_real_addr cv_c
                                                                                    (cv_data_to_word_adjust_var
                                                                                      (cv_fst cv_args)))
                                                                                  (cv.Pair
                                                                                    (cv_data_to_word_real_offset cv_c
                                                                                      (cv_data_to_word_adjust_var
                                                                                        (cv_fst (cv_snd cv_args))))
                                                                                    (cv.Num 0)))))))
                                                                        (cv.Pair (cv.Num 7)
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair
                                                                                  (cv.Pair
                                                                                    (cv_data_to_word_adjust_var cv_dest)
                                                                                    (cv.Num 0))
                                                                                  (cv.Pair
                                                                                    (cv_data_to_word_adjust_sets
                                                                                      (cv_data_to_word_get_names
                                                                                        cv_names))
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair cv_secn cv_l)))))
                                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 41))
                                                                                (cv.Pair
                                                                                  (cv.Pair
                                                                                    (cv_data_to_word_adjust_var
                                                                                      (cv_fst
                                                                                        (cv_snd (cv_snd cv_args))))
                                                                                    (cv.Pair (cv.Num 11)
                                                                                      (cv.Pair (cv.Num 13)
                                                                                        (cv.Pair (cv.Num 3)
                                                                                          (cv.Num 0)))))
                                                                                  (cv.Num
                                                                                    0)))))))))))))))))))))))))))))))))))
              (cv_add cv_l (cv.Num 1)))
            (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)))
        (cv.Pair (cv.Num 0) cv_l))
      (cv.Pair (cv.Num 0) cv_l))
    (cv.Pair (cv.Num 0) cv_l)

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2.
    cv_data_to_word_assign_DerefBit cv_c cv_l cv_dest cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                           (cv$Pair (cv_data_to_word_real_bit_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv_data_to_word_adjust_var cv_v2))
                                                                           (cv$Pair (cv$Num 0) (cv$Num 1))))) (cv$Num 0))))))))
                                             (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv$Num 1))))))))))) cv_l -/
def cv_data_to_word_assign_DerefBit (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv_data_to_word_real_bit_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                            (cv.Pair
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 5)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))
                                                  (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                            (cv.Num 0))))))))
                              (cv.Num 0)))))
                      (cv.Pair (cv.Num 0) (cv.Num 1)))))))))))
    cv_l

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2.
    cv_data_to_word_assign_DerefByte cv_c cv_l cv_dest cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                           (cv$Pair (cv_data_to_word_real_byte_offset cv_c (cv_data_to_word_adjust_var cv_v2))
                              (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 0) (cv$Num 1)))))))))))
      cv_l -/
def cv_data_to_word_assign_DerefByte (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv_data_to_word_real_byte_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Div cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv_if (cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
         (let
            cv0 =
              cv$Pair (cv$Num 9)
                (cv$Pair (cv_data_to_word_SmallDivMod (cv$Num 0) cv_v1 cv_v2)
                   (cv$Pair (cv$Num 9)
                      (cv$Pair
                         (cv$Pair (cv$Num 3)
                            (cv$Pair (cv$Num 5)
                               (cv_data_to_word_ShiftVar
                                  (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                  (cv$Num 1) (cv$Num 1)
                                  (cv_sub
                                     (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                     (cv$Num 2)))))
                         (cv$Pair (cv$Num 10)
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 5)
                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                     (cv$Pair
                                        (cv$Pair (cv$Num 7)
                                           (cv$Pair (cv$Num 8)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                       (cv$Pair
                                                          (cv_data_to_word_adjust_sets
                                                             (cv_data_to_word_get_names cv_names))
                                                          (cv$Pair (cv$Num 0) (cv$Pair cv_secn (cv_add cv_l (cv$Num 1)))))))
                                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                    (cv$Pair
                                                       (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                          (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                       (cv$Num 0))))))
                                        (cv$Pair (cv$Num 3)
                                           (cv$Pair (cv$Num 1)
                                              (cv_data_to_word_ShiftVar
                                                 (cv_asm_arch_width_bits
                                                    (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                 (cv$Num 0) (cv$Num 1) (cv$Num 1))))))))))))
          in
            cv$Pair (cv$Num 9)
              (cv$Pair
                 (cv$Pair (cv$Num 3)
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 10)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                   (cv$Pair
                                      (cv_if
                                         (cv_if (cv_data_to_word_recordtype.config.seldef.has_div cv_c) (cv$Num 1)
                                            (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c))
                                         (cv$Pair (cv$Num 10)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                     (cv$Pair cv0
                                                        (cv$Pair (cv$Num 9)
                                                           (cv$Pair
                                                              (cv_if
                                                                 (cv_data_to_word_recordtype.config.seldef.has_div cv_c)
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 2)
                                                                       (cv$Pair (cv$Num 2)
                                                                          (cv$Pair (cv$Num 1)
                                                                             (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                                                (cv_data_to_word_adjust_var cv_v2))))))
                                                                 (cv$Pair (cv$Num 9)
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 3)
                                                                          (cv$Pair (cv$Num 1)
                                                                             (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                                       (cv$Pair (cv$Num 2)
                                                                          (cv$Pair (cv$Num 2)
                                                                             (cv$Pair (cv$Num 4)
                                                                                (cv$Pair (cv$Num 1)
                                                                                   (cv$Pair (cv$Num 3)
                                                                                      (cv$Pair (cv$Num 1)
                                                                                         (cv$Pair
                                                                                            (cv_data_to_word_adjust_var
                                                                                               cv_v1)
                                                                                            (cv_data_to_word_adjust_var
                                                                                               cv_v2)))))))))))
                                                              (cv$Pair (cv$Num 3)
                                                                 (cv$Pair (cv$Num 1)
                                                                    (cv_data_to_word_ShiftVar
                                                                       (cv_asm_arch_width_bits
                                                                          (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                             cv_c)) (cv$Num 0) (cv$Num 1) (cv$Num 1)))))))))))
                                         cv0)
                                      (cv$Pair (cv$Num 7)
                                         (cv$Pair (cv$Num 8)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                     (cv$Pair
                                                        (cv_data_to_word_adjust_sets
                                                           (cv_data_to_word_get_names cv_names))
                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                  (cv$Pair
                                                     (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                        (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                     (cv$Num 0)))))))))))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1)) (cv$Num 0))))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair
                                       (cv_data_to_word_ShiftVar
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                          (cv$Num 1)
                                          (cv_sub
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)))
                                       (cv$Num 0)))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv_data_to_word_SmallnumDivCall (cv$Num 0) cv_secn (cv_add cv_l (cv$Num 1)) cv_dest
                                       cv_names cv_v1 cv_v2)
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                         (cv$Pair
                                                            (cv_data_to_word_adjust_sets
                                                               (cv_data_to_word_get_names cv_names))
                                                            (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                      (cv$Pair
                                                         (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                            (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                         (cv$Num 0))))))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1))
                                                   (cv$Num 0)))))))))))))))) (cv_add cv_l (cv$Num 2)) -/
def cv_data_to_word_assign_Div (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
      (let cv0 :=
        cv.Pair (cv.Num 9)
          (cv.Pair (cv_data_to_word_SmallDivMod (cv.Num 0) cv_v1 cv_v2)
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv_data_to_word_ShiftVar
                      (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv.Num 1) (cv.Num 1)
                      (cv_sub
                        (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv.Num 2)))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                    (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn (cv_add cv_l (cv.Num 1)))))))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                  (cv.Pair
                                    (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                      (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                    (cv.Num 0))))))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 1)
                              (cv_data_to_word_ShiftVar
                                (cv_asm_arch_width_bits
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                (cv.Num 0) (cv.Num 1) (cv.Num 1))))))))))));
      cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv_if
                          (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_div cv_c) (cv.Num 1)
                            (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                  (cv.Pair cv0
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_div cv_c)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                    (cv_data_to_word_adjust_var cv_v2))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 4)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                            (cv_data_to_word_adjust_var cv_v2)))))))))))
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 1)
                                            (cv_data_to_word_ShiftVar
                                              (cv_asm_arch_width_bits
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                              (cv.Num 0) (cv.Num 1) (cv.Num 1)))))))))))
                          cv0)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 8)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                  (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                (cv.Pair
                                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                    (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                  (cv.Num 0)))))))))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1)) (cv.Num 0))))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 1) (cv.Num 1)
                            (cv_sub
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 1)))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv_data_to_word_SmallnumDivCall (cv.Num 0) cv_secn (cv_add cv_l (cv.Num 1)) cv_dest cv_names
                          cv_v1 cv_v2)
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                      (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                    (cv.Pair
                                      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                        (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                      (cv.Num 0))))))
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1))
                                  (cv.Num 0))))))))))))))))
    (cv_add cv_l (cv.Num 2))

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2.
    cv_data_to_word_assign_El cv_c cv_l cv_dest cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                        (cv$Pair (cv_data_to_word_real_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))))))
      cv_l -/
def cv_data_to_word_assign_El (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                (cv.Pair (cv_data_to_word_real_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0))))))))
    cv_l

/- HOL4: ∀cv_c cv_n cv_l cv_dest cv_v1.
    cv_data_to_word_assign_ElemAt cv_c cv_n cv_l cv_dest cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv_mul (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                 (cv_add cv_n (cv$Num 1)))) (cv$Num 0)))))))) cv_l -/
def cv_data_to_word_assign_ElemAt (cv_c : cv) (cv_n : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv_mul (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv_add cv_n (cv.Num 1))))
                  (cv.Num 0))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Equal cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                                 (cv$Pair
                                                                                    (cv_data_to_word_adjust_sets
                                                                                       (cv_data_to_word_get_names
                                                                                          cv_names))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_secn cv_l)))))
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                                 (cv$Num 0))))))
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1))))))))))))))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 2))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Equal (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 10)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 8)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                                      (cv.Pair
                                                        (cv_data_to_word_adjust_sets
                                                          (cv_data_to_word_get_names cv_names))
                                                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0)))
                                                      (cv.Num 0))))))
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1))))))))))))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                  (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_p cv_c cv_secn cv_l cv_dest cv_names cv_v.
    cv_data_to_word_assign_EqualConst cv_p cv_c cv_secn cv_l cv_dest cv_names cv_v =
    (let
       cv0 = cv_data_to_word_part_to_words cv_c (cv$Num 0) cv_p (cv$Num 0)
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
               (cv_if (cv_fst (cv_fst (cv_snd cv0)))
                  (cv$Pair
                     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_asm_arch_bytes
                                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                         (cv$Num 0)))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv_data_to_word_MemEqList cv_c (cv$Num 0)
                                                (cv_map_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 1) (cv$Num 1))))))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 3)
                                             (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv_data_to_word_MemEqList cv_c (cv$Num 0)
                                                (cv_map_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 1) (cv$Num 1)))))))))))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst cv_p))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_v)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv_data_to_word_real_addr cv_c
                                                               (cv_data_to_word_adjust_var cv_v))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv_data_to_word_MemEqList cv_c (cv$Num 0)
                                                               (cv_map_snd (cv_snd (cv_snd cv0))))
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                                  (cv$Pair (cv$Num 1) (cv$Num 1)))))))))))))))
                           (cv$Num 0))) cv_l)
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv0))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))
                     cv_l)) (cv$Num 0)) (cv$Num 0))
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
            cv_l)) -/
def cv_data_to_word_assign_EqualConst (cv_p : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v : cv) : cv :=
  let cv0 := cv_data_to_word_part_to_words cv_c (cv.Num 0) cv_p (cv.Num 0);
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
        (cv_if (cv_fst (cv_fst (cv_snd cv0)))
          (cv.Pair
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0)))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv_data_to_word_MemEqList cv_c (cv.Num 0) (cv_map_snd (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 1) (cv.Num 1))))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv_data_to_word_MemEqList cv_c (cv.Num 0) (cv_map_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 1) (cv.Num 1)))))))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst cv_p))
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_data_to_word_adjust_var cv_v)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 3)
                                      (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv_data_to_word_MemEqList cv_c (cv.Num 0) (cv_map_snd (cv_snd (cv_snd cv0))))
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                          (cv.Pair (cv.Num 1) (cv.Num 1)))))))))))))))
                (cv.Num 0)))
            cv_l)
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_adjust_var cv_v)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv0))))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
            cv_l))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))) cv_l)

/- HOL4: ∀cv_ffi_index cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_FFI cv_ffi_index cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_if
      (cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_c))
         (cv_eq cv_ffi_index (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))) cv_l)
      (let
         cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
         cv1 = cv$Pair (cv$Num 3) cv0;
         cv2 =
           cv_sub
             (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
             (cv_data_to_word_recordtype.config.seldef.len_size cv_c);
         cv3 = cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)));
         cv4 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2);
         cv5 = cv$Pair (cv$Num 3) cv4;
         cv6 = cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv5 (cv$Pair (cv$Num 0) cv2)))
       in
         cv$Pair
           (cv$Pair (cv$Num 9)
              (cv$Pair
                 (cv$Pair (cv$Num 3)
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4)
                          (cv$Pair (cv$Num 0)
                             (cv$Pair cv0
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                   (cv$Num 0)))))))
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 4)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair cv3
                                      (cv$Pair
                                         (cv$Pair (cv$Num 0)
                                            (cv_asm_arch_bytes
                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0)))))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 5)
                                   (cv_if (cv_eq cv_ffi_index (cv$Pair (cv$Num 0) (cv$Num 0)))
                                      (cv$Pair (cv$Num 0) (cv$Num 0))
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair cv4
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 0)
                                                     (cv_asm_arch_bytes
                                                        (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                  (cv$Num 0))))))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 7)
                                         (cv_if (cv_eq cv_ffi_index (cv$Pair (cv$Num 0) (cv$Num 0)))
                                            (cv$Pair (cv$Num 0) (cv$Num 0))
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair cv6
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_asm_arch_bytes
                                                              (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                        (cv$Num 0))))))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 23)
                                            (cv$Pair cv_ffi_index
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 5)
                                                        (cv$Pair (cv$Num 7)
                                                           (cv_data_to_word_adjust_sets
                                                              (cv_if (cv_ispair cv_names) (cv_snd cv_names) (cv$Num 0)))))))))
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                               (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))) cv_l) -/
def cv_data_to_word_assign_FFI (cv_ffi_index : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if
    (cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_c))
      (cv_eq cv_ffi_index (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))) cv_l)
    (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
    let cv1 := cv.Pair (cv.Num 3) cv0;
    let cv2 :=
      cv_sub
        (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
          (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
        (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
    let cv3 := cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)));
    let cv4 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2);
    let cv5 := cv.Pair (cv.Num 3) cv4;
    let cv6 := cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv5 (cv.Pair (cv.Num 0) cv2)));
    cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair cv0
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                      (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair cv3
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv_if (cv_eq cv_ffi_index (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair cv4
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv_if (cv_eq cv_ffi_index (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair cv6
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 23)
                            (cv.Pair cv_ffi_index
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 7)
                                      (cv_data_to_word_adjust_sets
                                        (cv_if (cv_ispair cv_names) (cv_snd cv_names) (cv.Num 0)))))))))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))))
      cv_l)

/- HOL4: ∀cv_fpb cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_FP_bop cv_fpb cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
      (cv_if (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 1)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 4)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 0)
                                               (cv_asm_arch_bytes
                                                  (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv$Num 0))))))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 0)
                                                     (cv_asm_arch_bytes
                                                        (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                  (cv$Num 0))))))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 3))))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) (cv$Num 5))))))
                                         (cv$Pair (cv$Num 9)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Num 4) (cv_data_to_word_fp_bop_inst cv_fpb)))
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 2)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 12)
                                                              (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Num 0))))))
                                                     (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv$Num 3))))))))))))))
                 cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 2)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 11)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_asm_arch_bytes
                                                              (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                        (cv$Num 0))))))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv$Num 13)
                                               (cv$Pair (cv$Num 3)
                                                  (cv$Pair (cv$Num 4)
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv_mul (cv$Num 2)
                                                                    (cv_asm_arch_bytes
                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c)))) (cv$Num 0))))))))
                                         (cv$Pair (cv$Num 9)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 3)
                                                  (cv$Pair (cv$Num 21)
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 0)
                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv_asm_arch_bytes
                                                                          (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                             cv_c))) (cv$Num 0))))))))
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 23)
                                                           (cv$Pair (cv$Num 3)
                                                              (cv$Pair (cv$Num 4)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                       (cv$Pair
                                                                          (cv$Pair (cv$Num 0)
                                                                             (cv_mul (cv$Num 2)
                                                                                (cv_asm_arch_bytes
                                                                                   (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                      cv_c)))) (cv$Num 0))))))))
                                                     (cv$Pair (cv$Num 9)
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 2)
                                                              (cv$Pair (cv$Num 4)
                                                                 (cv$Pair (cv$Num 13)
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv$Pair (cv$Num 13) (cv$Num 11))))))
                                                           (cv$Pair (cv$Num 9)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 4)
                                                                       (cv$Pair (cv$Num 13)
                                                                          (cv$Pair (cv$Num 1)
                                                                             (cv$Pair (cv$Num 23) (cv$Num 21))))))
                                                                 (cv$Pair (cv$Num 9)
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 2)
                                                                          (cv$Pair (cv$Num 4)
                                                                             (cv_data_to_word_fp_bop_inst cv_fpb)))
                                                                       (cv$Pair (cv$Num 9)
                                                                          (cv$Pair
                                                                             (cv$Pair (cv$Num 2)
                                                                                (cv$Pair (cv$Num 4)
                                                                                   (cv$Pair (cv$Num 12)
                                                                                      (cv$Pair (cv$Num 5)
                                                                                         (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                                                             (cv_data_to_word_WriteWord64_on_32 cv_c
                                                                                (cv_snd cv0) cv_dest (cv$Num 5)
                                                                                (cv$Num 3)))))))))))))))))))))) cv_l)
              (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))) -/
def cv_data_to_word_assign_FP_bop (cv_fpb : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv_if
      (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 1);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 3))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Num 5))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_data_to_word_fp_bop_inst cv_fpb)))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 0))))))
                                  (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv.Num 3))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 2);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 11)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 13)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv_mul (cv.Num 2)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                        (cv.Num 0))))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 21)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv_asm_arch_bytes
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv.Num 0))))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 23)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 0)
                                                  (cv_mul (cv.Num 2)
                                                    (cv_asm_arch_bytes
                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                        cv_c))))
                                                (cv.Num 0))))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 13) (cv.Num 11))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 13)
                                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 23) (cv.Num 21))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 4) (cv_data_to_word_fp_bop_inst cv_fpb)))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 12)
                                                        (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                                                  (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest
                                                    (cv.Num 5) (cv.Num 3))))))))))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)))

/- HOL4: ∀cv_fpc cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_FP_cmp cv_fpc cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
      (cv_if (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                       (cv$Num 0))))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 0)
                                                (cv_asm_arch_bytes
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                             (cv$Num 0))))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 3))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) (cv$Num 5))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv_data_to_word_fp_cmp_inst cv_fpc)))
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv_data_to_word_ShiftVar (cv$Num 64) (cv$Num 0) (cv$Num 3) (cv$Num 1))))))))))))))
            cv_l)
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 11)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv_asm_arch_bytes
                                                         (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                   (cv$Num 0))))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 13)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_mul (cv$Num 2)
                                                               (cv_asm_arch_bytes
                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                     cv_c)))) (cv$Num 0))))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 21)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_asm_arch_bytes
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 23)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_mul (cv$Num 2)
                                                                           (cv_asm_arch_bytes
                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                 cv_c)))) (cv$Num 0))))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 13)
                                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 13) (cv$Num 11))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 13)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 23) (cv$Num 21))))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv_data_to_word_fp_cmp_inst cv_fpc)))
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                                        (cv_data_to_word_ShiftVar
                                                                           (cv_asm_arch_width_bits
                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                 cv_c)) (cv$Num 0) (cv$Num 3) (cv$Num 1))))))))))))))))))))))
            cv_l)) -/
def cv_data_to_word_assign_FP_cmp (cv_fpc : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv_if
      (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                          (cv.Num 0))))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv_asm_arch_bytes
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv.Num 0))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 3))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Num 5))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_data_to_word_fp_cmp_inst cv_fpc)))
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                (cv_data_to_word_ShiftVar (cv.Num 64) (cv.Num 0) (cv.Num 3) (cv.Num 1))))))))))))))
        cv_l)
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 11)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_asm_arch_bytes
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 13)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv_mul (cv.Num 2)
                                          (cv_asm_arch_bytes
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                      (cv.Num 0))))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 21)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 23)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_mul (cv.Num 2)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))))
                                              (cv.Num 0))))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 13) (cv.Num 11))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 13)
                                              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 23) (cv.Num 21))))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 4) (cv_data_to_word_fp_cmp_inst cv_fpc)))
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv_data_to_word_ShiftVar
                                                  (cv_asm_arch_width_bits
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))
                                                  (cv.Num 0) (cv.Num 3) (cv.Num 1))))))))))))))))))))))
        cv_l))

/- HOL4: ∀cv_fpt cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 cv_v3.
    cv_data_to_word_assign_FP_top cv_fpt cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 cv_v3 =
    cv_if
      (cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c)) (cv$Num 1)
         (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_fp_tern cv_c)))
      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
      (cv_if (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 1)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 4)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 0)
                                               (cv_asm_arch_bytes
                                                  (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv$Num 0))))))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 0)
                                                     (cv_asm_arch_bytes
                                                        (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                  (cv$Num 0))))))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 7)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair
                                                     (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v3))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_asm_arch_bytes
                                                              (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                        (cv$Num 0))))))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 3))))))
                                         (cv$Pair (cv$Num 9)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Num 4)
                                                     (cv$Pair (cv$Num 13)
                                                        (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) (cv$Num 5))))))
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 2)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 13)
                                                              (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Num 7))))))
                                                     (cv$Pair (cv$Num 9)
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 2)
                                                              (cv$Pair (cv$Num 4) (cv_data_to_word_fp_top_inst cv_fpt)))
                                                           (cv$Pair (cv$Num 9)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 4)
                                                                       (cv$Pair (cv$Num 12)
                                                                          (cv$Pair (cv$Num 3)
                                                                             (cv$Pair (cv$Num 5) (cv$Num 0))))))
                                                                 (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest
                                                                    (cv$Num 3)))))))))))))))))) cv_l)
              (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 2)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 19)
                                         (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v3))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv$Num 11)
                                               (cv$Pair (cv$Num 3)
                                                  (cv$Pair (cv$Num 4)
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv_asm_arch_bytes
                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                       cv_c))) (cv$Num 0))))))))
                                         (cv$Pair (cv$Num 9)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 3)
                                                  (cv$Pair (cv$Num 13)
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 0)
                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv_mul (cv$Num 2)
                                                                          (cv_asm_arch_bytes
                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                cv_c)))) (cv$Num 0))))))))
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 21)
                                                           (cv$Pair (cv$Num 3)
                                                              (cv$Pair (cv$Num 4)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                       (cv$Pair
                                                                          (cv$Pair (cv$Num 0)
                                                                             (cv_asm_arch_bytes
                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                   cv_c))) (cv$Num 0))))))))
                                                     (cv$Pair (cv$Num 9)
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 3)
                                                              (cv$Pair (cv$Num 23)
                                                                 (cv$Pair (cv$Num 3)
                                                                    (cv$Pair (cv$Num 4)
                                                                       (cv$Pair (cv$Num 0)
                                                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                             (cv$Pair
                                                                                (cv$Pair (cv$Num 0)
                                                                                   (cv_mul (cv$Num 2)
                                                                                      (cv_asm_arch_bytes
                                                                                         (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                            cv_c)))) (cv$Num 0))))))))
                                                           (cv$Pair (cv$Num 9)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 3)
                                                                    (cv$Pair (cv$Num 31)
                                                                       (cv$Pair (cv$Num 3)
                                                                          (cv$Pair (cv$Num 4)
                                                                             (cv$Pair (cv$Num 0)
                                                                                (cv$Pair
                                                                                   (cv$Pair (cv$Num 1) (cv$Num 19))
                                                                                   (cv$Pair
                                                                                      (cv$Pair (cv$Num 0)
                                                                                         (cv_asm_arch_bytes
                                                                                            (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                               cv_c))) (cv$Num 0))))))))
                                                                 (cv$Pair (cv$Num 9)
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 3)
                                                                          (cv$Pair (cv$Num 33)
                                                                             (cv$Pair (cv$Num 3)
                                                                                (cv$Pair (cv$Num 4)
                                                                                   (cv$Pair (cv$Num 0)
                                                                                      (cv$Pair
                                                                                         (cv$Pair (cv$Num 1) (cv$Num 19))
                                                                                         (cv$Pair
                                                                                            (cv$Pair (cv$Num 0)
                                                                                               (cv_mul (cv$Num 2)
                                                                                                  (cv_asm_arch_bytes
                                                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                        cv_c))))
                                                                                            (cv$Num 0))))))))
                                                                       (cv$Pair (cv$Num 9)
                                                                          (cv$Pair
                                                                             (cv$Pair (cv$Num 2)
                                                                                (cv$Pair (cv$Num 4)
                                                                                   (cv$Pair (cv$Num 13)
                                                                                      (cv$Pair (cv$Num 0)
                                                                                         (cv$Pair (cv$Num 13)
                                                                                            (cv$Num 11))))))
                                                                             (cv$Pair (cv$Num 9)
                                                                                (cv$Pair
                                                                                   (cv$Pair (cv$Num 2)
                                                                                      (cv$Pair (cv$Num 4)
                                                                                         (cv$Pair (cv$Num 13)
                                                                                            (cv$Pair (cv$Num 1)
                                                                                               (cv$Pair (cv$Num 23)
                                                                                                  (cv$Num 21))))))
                                                                                   (cv$Pair (cv$Num 9)
                                                                                      (cv$Pair
                                                                                         (cv$Pair (cv$Num 2)
                                                                                            (cv$Pair (cv$Num 4)
                                                                                               (cv$Pair (cv$Num 13)
                                                                                                  (cv$Pair (cv$Num 2)
                                                                                                     (cv$Pair
                                                                                                        (cv$Num 33)
                                                                                                        (cv$Num 31))))))
                                                                                         (cv$Pair (cv$Num 9)
                                                                                            (cv$Pair
                                                                                               (cv$Pair (cv$Num 2)
                                                                                                  (cv$Pair (cv$Num 4)
                                                                                                     (cv_data_to_word_fp_top_inst
                                                                                                        cv_fpt)))
                                                                                               (cv$Pair (cv$Num 9)
                                                                                                  (cv$Pair
                                                                                                     (cv$Pair (cv$Num 2)
                                                                                                        (cv$Pair
                                                                                                           (cv$Num 4)
                                                                                                           (cv$Pair
                                                                                                              (cv$Num 12)
                                                                                                              (cv$Pair
                                                                                                                 (cv$Num
                                                                                                                    5)
                                                                                                                 (cv$Pair
                                                                                                                    (cv$Num
                                                                                                                       3)
                                                                                                                    (cv$Num
                                                                                                                       0))))))
                                                                                                     (cv_data_to_word_WriteWord64_on_32
                                                                                                        cv_c
                                                                                                        (cv_snd cv0)
                                                                                                        cv_dest
                                                                                                        (cv$Num 5)
                                                                                                        (cv$Num 3))))))))))))))))))))))))))))))
                 cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))) -/
def cv_data_to_word_assign_FP_top (cv_fpt : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v3 : cv) : cv :=
  cv_if
    (cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c)) (cv.Num 1)
      (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_tern cv_c)))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv_if
      (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 1);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v3))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 3))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Num 5))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Num 7))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_data_to_word_fp_top_inst cv_fpt)))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 12)
                                                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 0))))))
                                          (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest
                                            (cv.Num 3))))))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 2);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 19) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v3))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 11)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv_asm_arch_bytes
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                        (cv.Num 0))))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 13)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv_mul (cv.Num 2)
                                                (cv_asm_arch_bytes
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                    cv_c))))
                                            (cv.Num 0))))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 21)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 0)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c)))
                                                (cv.Num 0))))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 23)
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv_mul (cv.Num 2)
                                                        (cv_asm_arch_bytes
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                            cv_c))))
                                                    (cv.Num 0))))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 31)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 0)
                                                          (cv_asm_arch_bytes
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                              cv_c)))
                                                        (cv.Num 0))))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 33)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 0)
                                                              (cv_mul (cv.Num 2)
                                                                (cv_asm_arch_bytes
                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                    cv_c))))
                                                            (cv.Num 0))))))))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 13)
                                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 13) (cv.Num 11))))))
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 13)
                                                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 23) (cv.Num 21))))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 4)
                                                              (cv.Pair (cv.Num 13)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 33) (cv.Num 31))))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 4)
                                                                  (cv_data_to_word_fp_top_inst cv_fpt)))
                                                              (cv.Pair (cv.Num 9)
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 2)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 12)
                                                                        (cv.Pair (cv.Num 5)
                                                                          (cv.Pair (cv.Num 3) (cv.Num 0))))))
                                                                  (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0)
                                                                    cv_dest (cv.Num 5)
                                                                    (cv.Num 3))))))))))))))))))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)))

/- HOL4: ∀cv_fpu cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_FP_uop cv_fpu cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
      (cv_if (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 1)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 4)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 0)
                                               (cv_asm_arch_bytes
                                                  (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv$Num 0))))))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 4)
                                   (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 3))))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv_data_to_word_fp_uop_inst cv_fpu)))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Num 1))))))
                                         (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv$Num 3)))))))))) cv_l)
              (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 2)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 11)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 0)
                                                     (cv_asm_arch_bytes
                                                        (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                  (cv$Num 0))))))))
                             (cv$Pair (cv$Num 9)
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 13)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_mul (cv$Num 2)
                                                              (cv_asm_arch_bytes
                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                    cv_c)))) (cv$Num 0))))))))
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 13)
                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 13) (cv$Num 11))))))
                                         (cv$Pair (cv$Num 9)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Num 4) (cv_data_to_word_fp_uop_inst cv_fpu)))
                                               (cv$Pair (cv$Num 9)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 2)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 12)
                                                              (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 3) (cv$Num 1))))))
                                                     (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest
                                                        (cv$Num 5) (cv$Num 3)))))))))))))) cv_l)
              (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))) -/
def cv_data_to_word_assign_FP_uop (cv_fpu : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_c))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv_if
      (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 1);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 3))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_data_to_word_fp_uop_inst cv_fpu)))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 1))))))
                          (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv.Num 3))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
      (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 2);
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 11)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 13)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_mul (cv.Num 2)
                                        (cv_asm_arch_bytes
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                    (cv.Num 0))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 13) (cv.Num 11))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_data_to_word_fp_uop_inst cv_fpu)))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv.Num 1))))))
                                  (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest (cv.Num 5)
                                    (cv.Num 3))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)))

/- HOL4: ∀cv_l cv_dest cv_v1.
    cv_data_to_word_assign_FinaliseCons cv_l cv_dest cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1)))) cv_l -/
def cv_data_to_word_assign_FinaliseCons (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_v1 cv_v2.
    cv_data_to_word_assign_FromList cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_v1 cv_v2 =
    cv_if (cv_eq (cv_data_to_word_encode_header cv_c (cv_mul (cv$Num 4) cv_tag) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
      (cv$Pair
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_mul (cv$Num 16) cv_tag))))
                  (cv$Pair (cv$Num 8)
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                              (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                 (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 7))
                           (cv$Pair
                              (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Pair (cv$Num 1) (cv$Num 0))))
                              (cv$Num 0)))))))) (cv_add cv_l (cv$Num 1))) -/
def cv_data_to_word_assign_FromList (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_tag : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (cv_eq (cv_data_to_word_encode_header cv_c (cv_mul (cv.Num 4) cv_tag) (cv.Num 0)) (cv.Num 0))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv.Pair
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_mul (cv.Num 16) cv_tag))))
            (cv.Pair (cv.Num 8)
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                    (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7))
                  (cv.Pair
                    (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                      (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Pair (cv.Num 1) (cv.Num 0))))
                    (cv.Num 0))))))))
      (cv_add cv_l (cv.Num 1)))

/- HOL4: ∀cv_c cv_n cv_l cv_dest.
    cv_data_to_word_assign_Global cv_c cv_n cv_l cv_dest =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 10))
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv_mul (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                 (cv_add cv_n (cv$Num 1)))) (cv$Num 0)))))))) cv_l -/
def cv_data_to_word_assign_Global (cv_c : cv) (cv_n : cv) (cv_l : cv) (cv_dest : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 10))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv_mul (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv_add cv_n (cv.Num 1))))
                  (cv.Num 0))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 cv_v3.
    cv_data_to_word_assign_Install cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 cv_v3 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var cv_v3))
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 15))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 16))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 5)
                                    (cv_data_to_word_ShiftVar
                                       (cv_asm_arch_width_bits
                                          (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                       (cv_data_to_word_adjust_var cv_v3) (cv$Num 1))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv_data_to_word_ShiftVar
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                             (cv$Num 3)
                                             (cv_asm_arch_shift
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5))
                                                      (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) (cv$Num 0))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 13))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 14))
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 5)
                                                                  (cv_data_to_word_real_addr cv_c
                                                                     (cv_data_to_word_adjust_var cv_v1))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair (cv$Num 5)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 5)))
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_sub
                                                                                       (cv_sub
                                                                                          (cv_asm_arch_width_bits
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c))
                                                                                          (cv_asm_arch_shift
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c)))
                                                                                       (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                          cv_c))))))))
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 5)
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 5))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv_asm_arch_bytes
                                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                   cv_c))) (cv$Num 0)))))))
                                                                        (cv$Pair (cv$Num 9)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 10)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 5))
                                                                                          (cv$Pair
                                                                                             (cv_data_to_word_GiveUp
                                                                                                (cv$Num 0)) (cv$Num 0))))))
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Num 15))))
                                                                                    (cv$Pair (cv$Num 7)
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair
                                                                                                      (cv_data_to_word_adjust_var
                                                                                                         cv_dest)
                                                                                                      (cv$Num 0))
                                                                                                   (cv$Pair
                                                                                                      (cv_data_to_word_adjust_sets
                                                                                                         (cv_data_to_word_get_names
                                                                                                            cv_names))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            cv_secn cv_l)))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 31))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv_data_to_word_adjust_var
                                                                                                            cv_v2)
                                                                                                         (cv$Pair
                                                                                                            (cv_data_to_word_adjust_var
                                                                                                               cv_v1)
                                                                                                            (cv$Num 0))))
                                                                                                   (cv$Num 0))))))))))))))))))))))))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Install (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v3 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var cv_v3))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 15))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 16))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 5)
                        (cv_data_to_word_ShiftVar
                          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv.Num 1) (cv_data_to_word_adjust_var cv_v3) (cv.Num 1))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv_data_to_word_ShiftVar
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 1) (cv.Num 3)
                              (cv_asm_arch_shift
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 5))
                                    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) (cv.Num 0))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 13))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 14))
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 5)
                                            (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 5)
                                                (cv.Pair (cv.Num 5)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 5)))
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_sub
                                                          (cv_sub
                                                            (cv_asm_arch_width_bits
                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                cv_c))
                                                            (cv_asm_arch_shift
                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                cv_c)))
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                            cv_c))))))))
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 5)
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 0)
                                                              (cv_asm_arch_bytes
                                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                  cv_c)))
                                                            (cv.Num 0)))))))
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 10)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 5))
                                                            (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) (cv.Num 0))))))
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 15))))
                                                        (cv.Pair (cv.Num 7)
                                                          (cv.Pair (cv.Num 8)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair
                                                                  (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                                                    (cv.Num 0))
                                                                  (cv.Pair
                                                                    (cv_data_to_word_adjust_sets
                                                                      (cv_data_to_word_get_names cv_names))
                                                                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 31))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv_data_to_word_adjust_var cv_v2)
                                                                      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                                        (cv.Num 0))))
                                                                  (cv.Num 0))))))))))))))))))))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_aw cv_allow_neg cv_l cv_dest cv_v.
    cv_data_to_word_assign_IsSmallnum cv_aw cv_allow_neg cv_l cv_dest cv_v =
    cv$Pair
      (cv_if cv_allow_neg
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_data_to_word_adjust_var cv_v)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v))
                              (cv$Pair (cv$Num 0) (cv_sub (cv_asm_arch_width_bits cv_aw) (cv$Num 1))))))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))
      cv_l -/
def cv_data_to_word_assign_IsSmallnum (cv_aw : cv) (cv_allow_neg : cv) (cv_l : cv) (cv_dest : cv) (cv_v : cv) : cv :=
  cv.Pair
    (cv_if cv_allow_neg
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_data_to_word_adjust_var cv_v)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
              (cv.Pair
                (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v))
                    (cv.Pair (cv.Num 0) (cv_sub (cv_asm_arch_width_bits cv_aw) (cv.Num 1))))))))
          (cv.Pair (cv.Num 10)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                  (cv.Pair
                    (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_len cv_v1.
    cv_data_to_word_assign_LenEq cv_c cv_secn cv_l cv_dest cv_names cv_len cv_v1 =
    cv_if (cv_sub cv_len (cv$Num 0))
      (cv_if
         (cv_lt (cv_add (cv$Num 1) cv_len) (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_bits cv_c)))
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv_data_to_word_all_ones
                                          (cv_add (cv_data_to_word_recordtype.config.seldef.len_bits cv_c) (cv$Num 1))
                                          (cv$Num 0))) (cv$Num 0)))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv_int_bitwise_int_or (cv_data_to_word_ptr_bits cv_c (cv$Num 0) cv_len) (cv$Num 1)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))
            cv_l)
         (cv_if
            (cv_lt cv_len
               (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
            (cv$Pair
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 1)
                                                (let
                                                   cv0 =
                                                     cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                                                   cv1 = cv$Pair (cv$Num 3) cv0;
                                                   cv2 =
                                                     cv_sub
                                                       (cv_asm_arch_width_bits
                                                          (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                       (cv_data_to_word_recordtype.config.seldef.len_size cv_c);
                                                   cv3 =
                                                     cv$Pair (cv$Num 5)
                                                       (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)))
                                                 in
                                                   cv3))))))))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 1) cv_len)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 0) (cv$Num 2))))
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))) cv_l)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
               cv_l)))
      (cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1)))
                                                   (cv$Pair (cv$Num 0)
                                                      (cv_sub
                                                         (cv_asm_arch_width_bits
                                                            (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                         (cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))))))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))
         cv_l) -/
def cv_data_to_word_assign_LenEq (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_len : cv) (cv_v1 : cv) : cv :=
  cv_if (cv_sub cv_len (cv.Num 0))
    (cv_if
      (cv_lt (cv_add (cv.Num 1) cv_len)
        (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_c)))
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv_data_to_word_all_ones
                            (cv_add (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_c) (cv.Num 1))
                            (cv.Num 0)))
                        (cv.Num 0)))))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv_int_bitwise_int_or (cv_data_to_word_ptr_bits cv_c (cv.Num 0) cv_len) (cv.Num 1)))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))
        cv_l)
      (cv_if
        (cv_lt cv_len
          (cv_exp (cv.Num 2)
            (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 1)
                                (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                                let cv1 := cv.Pair (cv.Num 3) cv0;
                                let cv2 :=
                                  cv_sub
                                    (cv_asm_arch_width_bits
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
                                let cv3 :=
                                  cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)));
                                cv3))))))))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 1) cv_len)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
          cv_l)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
          cv_l)))
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1)))
                                  (cv.Pair (cv.Num 0)
                                    (cv_sub
                                      (cv_asm_arch_width_bits
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))))))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
      cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_Length cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (let
               cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
               cv1 = cv$Pair (cv$Num 3) cv0;
               cv2 =
                 cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                   (cv_data_to_word_recordtype.config.seldef.len_size cv_c);
               cv3 = cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)))
             in
               cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair cv3 (cv$Pair (cv$Num 0) (cv$Num 1))))))) cv_l -/
def cv_data_to_word_assign_Length (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
        let cv1 := cv.Pair (cv.Num 3) cv0;
        let cv2 :=
          cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
        let cv3 := cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)));
        cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair cv3 (cv.Pair (cv.Num 0) (cv.Num 1)))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_LengthBlock cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 10)
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv_data_to_word_adjust_var cv_v1)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                  (cv$Pair
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                           (let
                              cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                              cv1 = cv$Pair (cv$Num 3) cv0;
                              cv2 =
                                cv_sub
                                  (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                  (cv_data_to_word_recordtype.config.seldef.len_size cv_c);
                              cv3 = cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)))
                            in
                              cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair cv3 (cv$Pair (cv$Num 0) (cv$Num 1))))))))))))
      cv_l -/
def cv_data_to_word_assign_LengthBlock (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 10)
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv_data_to_word_adjust_var cv_v1)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                  (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
                  let cv1 := cv.Pair (cv.Num 3) cv0;
                  let cv2 :=
                    cv_sub
                      (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
                  let cv3 := cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)));
                  cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair cv3 (cv.Pair (cv.Num 0) (cv.Num 1))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_LengthByte cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (let
               cv0 = cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
               cv1 = cv$Pair (cv$Num 3) cv0;
               cv2 =
                 cv_sub
                   (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                   (cv_data_to_word_recordtype.config.seldef.len_size cv_c);
               cv3 = cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv1 (cv$Pair (cv$Num 0) cv2)));
               cv4 =
                 cv$Pair (cv$Num 4)
                   (cv$Pair (cv$Num 1)
                      (cv$Pair cv3
                         (cv$Pair
                            (cv$Pair (cv$Num 0)
                               (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                            (cv$Num 0))))
             in
               cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair cv4 (cv$Pair (cv$Num 0) (cv$Num 1))))))) cv_l -/
def cv_data_to_word_assign_LengthByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (let cv0 := cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1);
        let cv1 := cv.Pair (cv.Num 3) cv0;
        let cv2 :=
          cv_sub
            (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
              (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c);
        let cv3 := cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv1 (cv.Pair (cv.Num 0) cv2)));
        let cv4 :=
          cv.Pair (cv.Num 4)
            (cv.Pair (cv.Num 1)
              (cv.Pair cv3
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                  (cv.Num 0))));
        cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair cv4 (cv.Pair (cv.Num 0) (cv.Num 1)))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Less cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                  (cv$Pair
                                                                     (cv_data_to_word_adjust_sets
                                                                        (cv_data_to_word_get_names cv_names))
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 19))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1)))))))))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 2))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Less (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                            (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                              (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1)))))))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                  (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_LessEq cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                  (cv$Pair
                                                                     (cv_data_to_word_adjust_sets
                                                                        (cv_data_to_word_get_names cv_names))
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 19))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1)))))))))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 2))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                   (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_LessEq (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                            (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                              (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1)))))))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                  (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_ListAppend cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    (let
       cv0 = cv_data_to_word_encode_header cv_c (cv$Num 0) (cv$Num 2)
     in
       cv_if (cv_ispair cv0)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 8)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                           (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                              (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 33))
                        (cv$Pair
                           (cv$Pair (cv_data_to_word_adjust_var cv_v2)
                              (cv$Pair (cv_data_to_word_adjust_var cv_v1) (cv$Num 0))) (cv$Num 0))))))
            (cv_add cv_l (cv$Num 1))) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_ListAppend (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 0) (cv.Num 2);
  cv_if (cv_ispair cv0)
    (cv.Pair
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 8)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                  (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 33))
              (cv.Pair
                (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Num 0)))
                (cv.Num 0))))))
      (cv_add cv_l (cv.Num 1)))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Mod cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv_if (cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                           (cv$Pair
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv_if (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                   (cv$Pair (cv_data_to_word_SmallDivMod (cv$Num 1) cv_v1 cv_v2)
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair
                                                                                 (cv_data_to_word_adjust_var cv_v1)
                                                                                 (cv_data_to_word_adjust_var cv_v2)))))))))))))))
                                       (cv_data_to_word_SmallDivMod (cv$Num 1) cv_v1 cv_v2))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 3)) (cv$Num 0))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                   (cv$Pair
                                                      (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                                      (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                (cv$Pair
                                                   (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                      (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                   (cv$Num 0))))))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1)) (cv$Num 0)))))))))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair
                                       (cv_data_to_word_ShiftVar
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                          (cv$Num 1)
                                          (cv_sub
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)))
                                       (cv$Num 0)))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv_data_to_word_SmallnumDivCall (cv$Num 1) cv_secn (cv_add cv_l (cv$Num 1)) cv_dest
                                       cv_names cv_v1 cv_v2)
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                         (cv$Pair
                                                            (cv_data_to_word_adjust_sets
                                                               (cv_data_to_word_get_names cv_names))
                                                            (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                      (cv$Pair
                                                         (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                            (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                         (cv$Num 0))))))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1))
                                                   (cv$Num 0)))))))))))))))) (cv_add cv_l (cv$Num 2)) -/
def cv_data_to_word_assign_Mod (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 10)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                  (cv.Pair
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                  (cv.Pair (cv_data_to_word_SmallDivMod (cv.Num 1) cv_v1 cv_v2)
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                      (cv_data_to_word_adjust_var cv_v2)))))))))))))))
                          (cv_data_to_word_SmallDivMod (cv.Num 1) cv_v1 cv_v2))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 3)) (cv.Num 0))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 8)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                  (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                (cv.Pair
                                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                    (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                  (cv.Num 0))))))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1)) (cv.Num 0)))))))))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 1) (cv.Num 1)
                            (cv_sub
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 1)))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv_data_to_word_SmallnumDivCall (cv.Num 1) cv_secn (cv_add cv_l (cv.Num 1)) cv_dest cv_names
                          cv_v1 cv_v2)
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                      (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                    (cv.Pair
                                      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                        (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                      (cv.Num 0))))))
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1))
                                  (cv.Num 0))))))))))))))))
    (cv_add cv_l (cv.Num 2))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Mult cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv_if (cv_data_to_word_recordtype.config.seldef.has_imul cv_c)
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv_data_to_word_ShiftVar
                        (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 2)
                        (cv_data_to_word_adjust_var cv_v1) (cv$Num 1))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 3)))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 7)
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                               (cv$Pair
                                                                  (cv_data_to_word_adjust_sets
                                                                     (cv_data_to_word_get_names cv_names))
                                                                  (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                            (cv$Pair
                                                               (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                                  (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                               (cv$Num 0)))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1)) (cv$Num 0))))))))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))
                                                         (cv$Num 0))))) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 1)
                                       (cv_data_to_word_ShiftVar
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                          (cv$Num 1) (cv$Num 1))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                     (cv$Pair
                                                                        (cv_data_to_word_adjust_sets
                                                                           (cv_data_to_word_get_names cv_names))
                                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                                        (cv$Pair (cv_data_to_word_adjust_var cv_v2)
                                                                           (cv$Num 0))) (cv$Num 0)))))))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1))
                                                (cv$Num 0))))))))))))))) (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Mult (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_imul cv_c)
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv_data_to_word_ShiftVar
                (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv.Num 2) (cv_data_to_word_adjust_var cv_v1) (cv.Num 1))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 3)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 7)
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                          (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                            (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                        (cv.Pair
                                          (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                            (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                          (cv.Num 0)))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1)) (cv.Num 0))))))))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                            (cv.Pair
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))
                                              (cv.Num 0)))))
                                      (cv.Num 0)))))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1)
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 1) (cv.Num 1) (cv.Num 1))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                              (cv.Pair
                                                (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                                (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                            (cv.Pair
                                              (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                              (cv.Num 0)))))))))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1))
                                (cv.Num 0)))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_l cv_dest cv_tag cv_args.
    cv_data_to_word_assign_MutCons cv_c cv_l cv_dest cv_tag cv_args =
    (let
       cv0 = cv_data_to_word_recordtype.config.seldef.gc_kind cv_c
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)
         (cv_data_to_word_assign_Cons cv_c cv_l cv_dest cv_tag cv_args)) -/
def cv_data_to_word_assign_MutCons (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_tag : cv) (cv_args : cv) : cv :=
  let cv0 := backend_cv.cv_data_to_word_recordtype.config.seldef.gc_kind cv_c;
  cv_if (cv_ispair cv0) (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)
    (cv_data_to_word_assign_Cons cv_c cv_l cv_dest cv_tag cv_args)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_PolyCompare cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 8)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                           (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                              (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21))
                        (cv$Pair
                           (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                              (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0))) (cv$Num 0))))))
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
                           (cv$Pair (cv$Num 0) (cv$Num 1))))))))) (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_PolyCompare (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Num 8)
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                  (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                (cv.Pair
                  (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                  (cv.Num 0))))))
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_data_to_word_adjust_var cv_dest)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
                  (cv.Pair (cv.Num 0) (cv.Num 1)))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_l cv_dest cv_v1 cv_v2.
    cv_data_to_word_assign_PtrEq cv_l cv_dest cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 25)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv$Pair (cv_data_to_word_adjust_var cv_v1)
               (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Pair (cv$Num 2) (cv$Num 0)))))) cv_l -/
def cv_data_to_word_assign_PtrEq (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 25)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv.Pair (cv_data_to_word_adjust_var cv_v1)
          (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Pair (cv.Num 2) (cv.Num 0))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_args.
    cv_data_to_word_assign_Ref cv_c cv_secn cv_l cv_dest cv_names cv_args =
    (let
       cv0 = cv_data_to_word_encode_header cv_c (cv$Num 2) (cv_LENGTH cv_args)
     in
       cv_if (cv_ispair cv0)
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv_mul
                                          (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                          (cv_add (cv_LENGTH cv_args) (cv$Num 1)))) (cv$Num 0)))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv_mul
                                                (cv_asm_arch_bytes
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (cv_add (cv_LENGTH cv_args) (cv$Num 1)))) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 1))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv0))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv_data_to_word_StoreEach cv_c (cv$Num 1)
                                             (cv$Pair (cv$Num 3) (cv_adjust_vars cv_args)) (cv$Num 0))
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                              (cv$Num 0)))))
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv_sub (cv_data_to_word_shift_length cv_c)
                                                                        (cv_asm_arch_shift
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c)))))))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))))))))))))
            cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_Ref (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_args : cv) : cv :=
  let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 2) (cv_LENGTH cv_args);
  cv_if (cv_ispair cv0)
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_mul
                          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv_add (cv_LENGTH cv_args) (cv.Num 1))))
                      (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_mul
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv_add (cv_LENGTH cv_args) (cv.Num 1))))
                          (cv.Num 0)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv0))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv_data_to_word_StoreEach cv_c (cv.Num 1) (cv.Pair (cv.Num 3) (cv_adjust_vars cv_args))
                            (cv.Num 0))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                                          (cv.Pair (cv.Num 0)
                                            (cv_sub (cv_data_to_word_shift_length cv_c)
                                              (cv_asm_arch_shift
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                  cv_c)))))))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))))))))))))
      cv_l)
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_RefArray cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    (let
       cv0 =
         cv_min (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
           (cv_div
              (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (cv$Num 16))
     in
       cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var cv_v1))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1)) (cv$Num 0))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv_data_to_word_AllocVar cv_c cv0
                              (cv_list_insert (cv$Pair cv_v1 (cv$Pair cv_v2 (cv$Num 0)))
                                 (cv_data_to_word_get_names cv_names)))
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                                          (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                             (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10))
                                       (cv$Pair
                                          (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0))) (cv$Num 0))))))))))))
         (cv_add cv_l (cv$Num 1))) -/
def cv_data_to_word_assign_RefArray (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  let cv0 :=
    cv_min (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
      (cv_div
        (cv_exp (cv.Num 2)
          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
        (cv.Num 16));
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv_data_to_word_BignumHalt (cv_data_to_word_adjust_var cv_v1))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1)) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv_data_to_word_AllocVar cv_c cv0
                  (cv_list_insert (cv.Pair cv_v1 (cv.Pair cv_v2 (cv.Num 0))) (cv_data_to_word_get_names cv_names)))
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                          (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                            (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10))
                        (cv.Pair
                          (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                            (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                          (cv.Num 0))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_immutable cv_v1 cv_v2.
    cv_data_to_word_assign_RefByte cv_c cv_secn cv_l cv_dest cv_names cv_immutable cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_if cv_immutable (cv$Num 0) (cv$Num 16)))))
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 8)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                           (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                              (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 9))
                        (cv$Pair
                           (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                              (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Pair (cv$Num 1) (cv$Num 0)))) (cv$Num 0))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_RefByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_immutable : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_if cv_immutable (cv.Num 0) (cv.Num 16)))))
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Num 8)
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                  (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 9))
                (cv.Pair
                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                    (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Pair (cv.Num 1) (cv.Num 0))))
                  (cv.Num 0))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_neq cv_start cv_end cv_needle cv_array.
    cv_data_to_word_assign_ScanByte cv_c cv_secn cv_l cv_dest cv_names cv_neq cv_start cv_end cv_needle cv_array =
    cv$Pair
      (cv$Pair (cv$Num 10)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_data_to_word_adjust_var cv_start)
               (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_end))
                  (cv$Pair
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_needle))
                                          (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 3)
                                       (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_array))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_asm_arch_bytes
                                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_data_to_word_adjust_var cv_start))
                                                                     (cv$Pair (cv$Num 0) (cv$Num 1))))) (cv$Num 0))))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_data_to_word_adjust_var cv_end))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_data_to_word_adjust_var cv_start))
                                                                        (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_start))))
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair
                                                                  (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                                     (cv$Num 0))
                                                                  (cv$Pair
                                                                     (cv_data_to_word_adjust_sets
                                                                        (cv_data_to_word_get_names cv_names))
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv_if cv_neq (cv$Num 40) (cv$Num 39)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 5)
                                                                           (cv$Pair (cv$Num 7) (cv$Num 0))))) (cv$Num 0))))))))))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                           (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_end))))))))) (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_ScanByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_neq : cv) (cv_start : cv) (cv_end : cv) (cv_needle : cv) (cv_array : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 10)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_data_to_word_adjust_var cv_start)
          (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_end))
            (cv.Pair
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_needle))
                            (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_array))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv_asm_arch_bytes
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 5)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_start))
                                              (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                        (cv.Num 0))))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 5)
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_end))
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_start))
                                                (cv.Num 0)))))
                                        (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_start))))
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                                            (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                              (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv_if cv_neq (cv.Num 40) (cv.Num 39)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 7) (cv.Num 0)))))
                                            (cv.Num 0))))))))))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                  (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_end)))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_n cv_l cv_dest cv_v1.
    cv_data_to_word_assign_SetGlobal cv_c cv_n cv_l cv_dest cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 10))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv_mul (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    (cv_add cv_n (cv$Num 1)))) (cv$Num 0))))) (cv_data_to_word_adjust_var cv_v1)))
            (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))) cv_l -/
def cv_data_to_word_assign_SetGlobal (cv_c : cv) (cv_n : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 10))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv_mul (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv_add cv_n (cv.Num 1))))
                    (cv.Num 0)))))
            (cv_data_to_word_adjust_var cv_v1)))
        (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))
    cv_l

/- HOL4: ∀cv_c cv_l cv_dest cv_v1.
    cv_data_to_word_assign_SetGlobalsPtr cv_c cv_l cv_dest cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 10) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
      cv_l -/
def cv_data_to_word_assign_SetGlobalsPtr (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 10) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_op cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Smallnum cv_c cv_secn cv_op cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv_if (cv_lt (cv$Num 4) cv_op)
         (cv_if (cv_lt (cv$Num 6) cv_op)
            (cv_if (cv_lt (cv$Num 7) cv_op)
               (cv_if (cv_lt (cv$Num 8) cv_op) (cv_data_to_word_SmallnumCompare (cv$Num 0) cv_dest cv_v1 cv_v2)
                  (cv_data_to_word_SmallnumCompare (cv$Num 6) cv_dest cv_v1 cv_v2))
               (cv_data_to_word_SmallnumCompare (cv$Num 2) cv_dest cv_v2 cv_v1))
            (cv_if (cv_lt (cv$Num 5) cv_op) (cv_data_to_word_SmallnumCompare (cv$Num 6) cv_dest cv_v2 cv_v1)
               (cv_data_to_word_SmallnumCompare (cv$Num 2) cv_dest cv_v1 cv_v2)))
         (cv_if (cv_lt (cv$Num 1) cv_op)
            (cv_if (cv_lt (cv$Num 2) cv_op)
               (cv_if (cv_lt (cv$Num 3) cv_op)
                  (cv_data_to_word_SmallnumDiv cv_c (cv$Num 1) cv_secn cv_l cv_dest cv_names cv_v1 cv_v2)
                  (cv_data_to_word_SmallnumDiv cv_c (cv$Num 0) cv_secn cv_l cv_dest cv_names cv_v1 cv_v2))
               (cv_data_to_word_SmallnumMul cv_c cv_dest cv_v1 cv_v2))
            (cv_if (cv_lt (cv$Num 0) cv_op)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))))))))
      (cv_add cv_l
         (cv_if
            (cv_if (cv_sub (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.has_idiv cv_c))
               (cv_if (cv_eq cv_op (cv$Num 3)) (cv$Num 1) (cv_eq cv_op (cv$Num 4))) (cv$Num 0)) (cv$Num 1) (cv$Num 0))) -/
def cv_data_to_word_assign_Smallnum (cv_c : cv) (cv_secn : cv) (cv_op : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv_if (cv_lt (cv.Num 4) cv_op)
      (cv_if (cv_lt (cv.Num 6) cv_op)
        (cv_if (cv_lt (cv.Num 7) cv_op)
          (cv_if (cv_lt (cv.Num 8) cv_op) (cv_data_to_word_SmallnumCompare (cv.Num 0) cv_dest cv_v1 cv_v2)
            (cv_data_to_word_SmallnumCompare (cv.Num 6) cv_dest cv_v1 cv_v2))
          (cv_data_to_word_SmallnumCompare (cv.Num 2) cv_dest cv_v2 cv_v1))
        (cv_if (cv_lt (cv.Num 5) cv_op) (cv_data_to_word_SmallnumCompare (cv.Num 6) cv_dest cv_v2 cv_v1)
          (cv_data_to_word_SmallnumCompare (cv.Num 2) cv_dest cv_v1 cv_v2)))
      (cv_if (cv_lt (cv.Num 1) cv_op)
        (cv_if (cv_lt (cv.Num 2) cv_op)
          (cv_if (cv_lt (cv.Num 3) cv_op)
            (cv_data_to_word_SmallnumDiv cv_c (cv.Num 1) cv_secn cv_l cv_dest cv_names cv_v1 cv_v2)
            (cv_data_to_word_SmallnumDiv cv_c (cv.Num 0) cv_secn cv_l cv_dest cv_names cv_v1 cv_v2))
          (cv_data_to_word_SmallnumMul cv_c cv_dest cv_v1 cv_v2))
        (cv_if (cv_lt (cv.Num 0) cv_op)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_data_to_word_adjust_var cv_dest)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_data_to_word_adjust_var cv_dest)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0))))))))))
    (cv_add cv_l
      (cv_if
        (cv_if (cv_sub (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv cv_c))
          (cv_if (cv_eq cv_op (cv.Num 3)) (cv.Num 1) (cv_eq cv_op (cv.Num 4))) (cv.Num 0))
        (cv.Num 1) (cv.Num 0)))

/- HOL4: ∀cv_dest cv_v cv_v1 cv_v2.
    cv_data_to_word_AssignCmp cv_dest cv_v cv_v1 cv_v2 =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv_data_to_word_SetBool cv_dest (cv$Num 5) cv_v1 (cv$Pair (cv$Num 0) cv_v2))
         (cv_data_to_word_SetBool cv_dest (cv$Num 5) cv_v2 (cv$Pair (cv$Num 0) cv_v1)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv_data_to_word_SetBool cv_dest (cv$Num 1) cv_v2 (cv$Pair (cv$Num 0) cv_v1))
         (cv_data_to_word_SetBool cv_dest (cv$Num 1) cv_v1 (cv$Pair (cv$Num 0) cv_v2))) -/
def cv_data_to_word_AssignCmp (cv_dest : cv) (cv_v : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv_data_to_word_SetBool cv_dest (cv.Num 5) cv_v1 (cv.Pair (cv.Num 0) cv_v2))
      (cv_data_to_word_SetBool cv_dest (cv.Num 5) cv_v2 (cv.Pair (cv.Num 0) cv_v1)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv_data_to_word_SetBool cv_dest (cv.Num 1) cv_v2 (cv.Pair (cv.Num 0) cv_v1))
      (cv_data_to_word_SetBool cv_dest (cv.Num 1) cv_v1 (cv.Pair (cv.Num 0) cv_v2)))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_b cv_cmp cv_v1 cv_v2.
    cv_data_to_word_assign_StringCmp cv_c cv_secn cv_l cv_dest cv_names cv_b cv_cmp cv_v1 cv_v2 =
    (let
       cv0 =
         cv_sub
           (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
              (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
           (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
     in
       cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                          (cv$Pair (cv$Num 0) cv0))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 3)))
                                                (cv$Pair (cv$Num 0) cv0))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv_if cv_b
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 11)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_asm_arch_bytes
                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c))) (cv$Num 0)))))))
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 13)
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv_asm_arch_bytes
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c))) (cv$Num 0)))))))
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 7) (cv$Num 0)))
                                                                                    (cv$Pair
                                                                                       (cv_data_to_word_adjust_sets
                                                                                          (cv_data_to_word_get_names
                                                                                             cv_names))
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair cv_secn cv_l)))))
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 38))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 11)
                                                                                       (cv$Pair (cv$Num 13)
                                                                                          (cv$Pair (cv$Num 7)
                                                                                             (cv$Pair (cv$Num 7)
                                                                                                (cv$Pair (cv$Num 7)
                                                                                                   (cv$Num 0))))))
                                                                                    (cv$Num 0)))))))))) (cv$Num 0))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 11)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv_asm_arch_bytes
                                                                        (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                           cv_c))) (cv$Num 0)))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 13)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_asm_arch_bytes
                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                 cv_c))) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 1) (cv$Num 5))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 7)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 7))))
                                                                                 (cv$Num 0))))))
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 5)
                                                                                    (cv$Pair (cv$Num 7) (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv_data_to_word_adjust_sets
                                                                                       (cv_data_to_word_get_names
                                                                                          cv_names))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_secn cv_l)))))
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 38))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 11)
                                                                                    (cv$Pair (cv$Num 13)
                                                                                       (cv$Pair (cv$Num 9)
                                                                                          (cv$Pair (cv$Num 5)
                                                                                             (cv$Pair (cv$Num 7)
                                                                                                (cv$Num 0))))))
                                                                                 (cv$Num 0)))))))))))))))
                                       (cv_data_to_word_AssignCmp (cv_data_to_word_adjust_var cv_dest) cv_cmp (cv$Num 5)
                                          (cv$Num 7)))))))))))) (cv_add cv_l (cv$Num 1))) -/
def cv_data_to_word_assign_StringCmp (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_b : cv) (cv_cmp : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  let cv0 :=
    cv_sub
      (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
        (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
      (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c));
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 1))) (cv.Pair (cv.Num 0) cv0))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 3))) (cv.Pair (cv.Num 0) cv0))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv_if cv_b
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 11)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv_asm_arch_bytes
                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                          cv_c)))
                                                    (cv.Num 0)))))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 13)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 0)
                                                          (cv_asm_arch_bytes
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                              cv_c)))
                                                        (cv.Num 0)))))))
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 8)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 7) (cv.Num 0)))
                                                      (cv.Pair
                                                        (cv_data_to_word_adjust_sets
                                                          (cv_data_to_word_get_names cv_names))
                                                        (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 38))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 11)
                                                        (cv.Pair (cv.Num 13)
                                                          (cv.Pair (cv.Num 7)
                                                            (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 7) (cv.Num 0))))))
                                                      (cv.Num 0))))))))))
                                    (cv.Num 0))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 11)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0)))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 13)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_asm_arch_bytes
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                    cv_c)))
                                              (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 5))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 7)
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 5))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 1) (cv.Num 7))))
                                                    (cv.Num 0))))))
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 7) (cv.Num 0)))
                                                    (cv.Pair
                                                      (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 38))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 11)
                                                      (cv.Pair (cv.Num 13)
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 7) (cv.Num 0))))))
                                                    (cv.Num 0)))))))))))))))
                        (cv_data_to_word_AssignCmp (cv_data_to_word_adjust_var cv_dest) cv_cmp (cv.Num 5)
                          (cv.Num 7))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_Sub cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 7)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 3)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 8)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                      (cv$Pair
                                                         (cv_data_to_word_adjust_sets
                                                            (cv_data_to_word_get_names cv_names))
                                                         (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 14))
                                                   (cv$Pair
                                                      (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                                         (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0)))
                                                      (cv$Num 0)))))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 1)) (cv$Num 0))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_Sub (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 7)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 3)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0))))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                    (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 14))
                                  (cv.Pair
                                    (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                      (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                                    (cv.Num 0)))))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 1)) (cv.Num 0))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_v1.
    cv_data_to_word_assign_TagEq cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_v1 =
    cv_if
      (cv_lt cv_tag
         (cv_div (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
            (cv$Num 4)))
      (cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1)
                                          (let
                                             cv0 = cv_data_to_word_adjust_var cv_v1;
                                             cv1 = cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c cv0)
                                           in
                                             cv$Pair (cv$Num 5)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 4)
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair cv1
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 0) (cv_data_to_word_tag_mask cv_c))
                                                                 (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv$Num 3))))))))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_mul (cv$Num 2) cv_tag))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))))
         cv_l)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))) cv_l) -/
def cv_data_to_word_assign_TagEq (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_tag : cv) (cv_v1 : cv) : cv :=
  cv_if
    (cv_lt cv_tag
      (cv_div
        (cv_exp (cv.Num 2)
          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
        (cv.Num 4)))
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 1)
                            (let cv0 := cv_data_to_word_adjust_var cv_v1;
                            let cv1 := cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c cv0);
                            cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair cv1
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_tag_mask cv_c)) (cv.Num 0)))))
                                  (cv.Pair (cv.Num 0) (cv.Num 3))))))))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_mul (cv.Num 2) cv_tag))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
      cv_l)
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_len cv_v1.
    cv_data_to_word_assign_TagLenEq cv_c cv_secn cv_l cv_dest cv_names cv_tag cv_len cv_v1 =
    cv_if (cv_if (cv_eq cv_len (cv$Num 0)) (cv_sub (cv$Num 1) (cv_backend_common_is_exn_tag cv_tag)) (cv$Num 0))
      (cv_if
         (cv_lt cv_tag
            (cv_div
               (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
               (cv$Num 4)))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv_mul (cv$Num 2) cv_tag))
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))) cv_l)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
            cv_l))
      (cv_if
         (cv_if
            (cv_lt (cv_add (cv$Num 1) cv_tag)
               (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.tag_bits cv_c)))
            (cv_lt (cv_add (cv$Num 1) cv_len)
               (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_bits cv_c))) (cv$Num 0))
         (cv$Pair
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv_data_to_word_all_ones (cv_data_to_word_small_shift_length cv_c) (cv$Num 0)))
                                    (cv$Num 0)))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv_int_bitwise_int_or (cv_data_to_word_ptr_bits cv_c cv_tag cv_len) (cv$Num 1)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))
            cv_l)
         (let
            cv0 = cv_data_to_word_encode_header cv_c (cv_mul (cv$Num 4) cv_tag) cv_len
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair
                             (cv$Pair (cv$Num 10)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Num 3)
                                                     (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))))))))
                             (cv$Pair (cv$Num 10)
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv0))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                  (cv$Pair (cv$Num 0) (cv$Num 2))))
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                  (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))) cv_l)
              (cv$Pair
                 (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))
                 cv_l))) -/
def cv_data_to_word_assign_TagLenEq (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_tag : cv) (cv_len : cv) (cv_v1 : cv) : cv :=
  cv_if (cv_if (cv_eq cv_len (cv.Num 0)) (cv_sub (cv.Num 1) (cv_backend_common_is_exn_tag cv_tag)) (cv.Num 0))
    (cv_if
      (cv_lt cv_tag
        (cv_div
          (cv_exp (cv.Num 2)
            (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
          (cv.Num 4)))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_data_to_word_adjust_var cv_v1)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_mul (cv.Num 2) cv_tag))
                (cv.Pair
                  (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
        cv_l)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
        cv_l))
    (cv_if
      (cv_if
        (cv_lt (cv_add (cv.Num 1) cv_tag)
          (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.tag_bits cv_c)))
        (cv_lt (cv_add (cv.Num 1) cv_len)
          (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_c)))
        (cv.Num 0))
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv_data_to_word_all_ones (cv_data_to_word_small_shift_length cv_c) (cv.Num 0)))
                        (cv.Num 0)))))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv_int_bitwise_int_or (cv_data_to_word_ptr_bits cv_c cv_tag cv_len) (cv.Num 1)))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))
        cv_l)
      (let cv0 := cv_data_to_word_encode_header cv_c (cv_mul (cv.Num 4) cv_tag) cv_len;
      cv_if (cv_ispair cv0)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 3)
                                  (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))))))))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv0))
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))
          cv_l)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))
          cv_l)))

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3.
    cv_data_to_word_assign_Update cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                           (cv$Pair (cv_data_to_word_real_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))
                  (cv_data_to_word_adjust_var cv_v3)))
            (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))) cv_l -/
def cv_data_to_word_assign_Update (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v3 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv_data_to_word_real_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))
            (cv_data_to_word_adjust_var cv_v3)))
        (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))
    cv_l

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3.
    cv_data_to_word_assign_UpdateBit cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                           (cv$Pair (cv_data_to_word_real_bit_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))
                                                   (cv$Pair (cv$Num 0) (cv$Num 1))))) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                           (cv$Pair (cv$Num 1) (cv$Num 5)))))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1)))
                                                                     (cv$Num 0))))) (cv$Num 0)))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v3))
                                                                  (cv$Pair (cv$Num 0) (cv$Num 1)))))
                                                         (cv$Pair (cv$Num 1) (cv$Num 5))))) (cv$Num 0)))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv$Num 1)
                                                   (cv_asm_arch_bytes
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))))
      cv_l -/
def cv_data_to_word_assign_UpdateBit (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v3 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv_data_to_word_real_bit_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                          (cv.Pair
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))
                                  (cv.Pair (cv.Num 0) (cv.Num 1)))))
                            (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 5)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                                  (cv.Pair (cv.Num 1) (cv.Num 5)))))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1))) (cv.Num 0)))))
                                      (cv.Num 0)))))
                              (cv.Pair
                                (cv.Pair (cv.Num 5)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 5)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v3))
                                            (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                      (cv.Pair (cv.Num 1) (cv.Num 5)))))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 7)
                                (cv.Pair (cv.Num 1)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))))
    cv_l

/- HOL4: ∀cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3.
    cv_data_to_word_assign_UpdateByte cv_c cv_l cv_dest cv_v1 cv_v2 cv_v3 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                           (cv$Pair (cv_data_to_word_real_byte_offset cv_c (cv_data_to_word_adjust_var cv_v2))
                              (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v3))
                                 (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 1)
                                       (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))) cv_l -/
def cv_data_to_word_assign_UpdateByte (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v3 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv_data_to_word_real_byte_offset cv_c (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v3))
                      (cv.Pair (cv.Num 0) (cv.Num 1)))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1)
                          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
    cv_l

/- HOL4: ∀cv_ev cv_c cv_l cv_dest cv_v1 cv_v2.
    cv_data_to_word_assign_UpdateThunk cv_ev cv_c cv_l cv_dest cv_v1 cv_v2 =
    cv_if (cv_lt (cv$Num 0) cv_ev)
      (cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 6)
                  (cv$Pair
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                 (cv$Num 0))))) (cv_data_to_word_adjust_var cv_v2)))
               (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))
         cv_l)
      (let
         cv0 = cv_data_to_word_encode_header cv_c (cv$Num 14) (cv$Num 1)
       in
         cv_if (cv_ispair cv0)
           (cv$Pair
              (cv$Pair (cv$Num 9)
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                    (cv$Pair (cv$Num 9)
                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv0))))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 3)))
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 6)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 0)
                                                           (cv_asm_arch_bytes
                                                              (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                        (cv$Num 0))))) (cv_data_to_word_adjust_var cv_v2)))
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))
              cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_UpdateThunk (cv_ev : cv) (cv_c : cv) (cv_l : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_ev)
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 6)
            (cv.Pair
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                      (cv.Num 0)))))
              (cv_data_to_word_adjust_var cv_v2)))
          (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))
      cv_l)
    (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 14) (cv.Num 1);
    cv_if (cv_ispair cv0)
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv0))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 3)))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 6)
                          (cv.Pair
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0)))))
                            (cv_data_to_word_adjust_var cv_v2)))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))
        cv_l)
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_WordFromInt cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    (let
       cv0 =
         cv_if (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
           (cv$Num 2) (cv$Num 1);
       cv1 = cv_data_to_word_encode_header cv_c (cv$Num 11) cv0
     in
       cv_if (cv_ispair cv1)
         (cv$Pair
            (cv_if (cv_eq cv0 (cv$Num 1))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                                   (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv_data_to_word_LoadBignum cv_c (cv$Num 1) (cv$Num 3)
                                             (cv_data_to_word_adjust_var cv_v1))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                           (cv$Num 0)))))))))))))))))))
                     (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv$Num 3))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                           (cv$Pair
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                                   (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                                         (cv$Pair (cv$Num 0) (cv$Num 31)))))))
                                          (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv$Num 3)
                                             (cv$Num 5))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1)
                                          (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 1)))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_asm_arch_bytes
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c))) (cv$Num 0))))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 7)
                                                            (cv_data_to_word_ShiftVar
                                                               (cv_asm_arch_width_bits
                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                     cv_c)) (cv$Num 1) (cv$Num 3)
                                                               (cv_sub
                                                                  (cv_asm_arch_width_bits
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))
                                                                  (cv_data_to_word_recordtype.config.seldef.len_size
                                                                     cv_c)))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 7)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 9)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0))))
                                                                                          (cv_data_to_word_WriteWord64_on_32
                                                                                             cv_c (cv_snd cv1) cv_dest
                                                                                             (cv$Num 5) (cv$Num 9))))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 9)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv_int_neg
                                                                                                      (cv$Num 1)))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     0))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Num
                                                                                                                        5))
                                                                                                                  (cv$Num
                                                                                                                     0)))))))
                                                                                                (cv_data_to_word_WriteWord64_on_32
                                                                                                   cv_c (cv_snd cv1)
                                                                                                   cv_dest (cv$Num 5)
                                                                                                   (cv$Num 9)))))))))))
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 9)
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 4)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
                                                                                                               (cv$Num 1))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv_mul
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv_asm_arch_bytes
                                                                                                                        (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                           cv_c))))
                                                                                                               (cv$Num 0))))))))
                                                                                          (cv_data_to_word_WriteWord64_on_32
                                                                                             cv_c (cv_snd cv1) cv_dest
                                                                                             (cv$Num 5) (cv$Num 9))))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 11)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 13)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Num 1))))
                                                                                                (cv$Pair (cv$Num 9)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 9)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     4)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Num
                                                                                                                              1))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv_mul
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv_asm_arch_bytes
                                                                                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                       cv_c))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     5)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        4)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           4)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv_int_neg
                                                                                                                                 (cv$Num
                                                                                                                                    1)))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Num
                                                                                                                                    5))
                                                                                                                              (cv$Num
                                                                                                                                 0)))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           9)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              4)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 4)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv_int_neg
                                                                                                                                       (cv$Num
                                                                                                                                          1)))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Num
                                                                                                                                          9))
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    5)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       15)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          11)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             5)
                                                                                                                                          (cv$Num
                                                                                                                                             13)))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              9)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       2)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          5)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             19)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                11)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   9)
                                                                                                                                                (cv$Num
                                                                                                                                                   13)))))))
                                                                                                                              (cv_data_to_word_WriteWord64_on_32
                                                                                                                                 cv_c
                                                                                                                                 (cv_snd
                                                                                                                                    cv1)
                                                                                                                                 cv_dest
                                                                                                                                 (cv$Num
                                                                                                                                    15)
                                                                                                                                 (cv$Num
                                                                                                                                    19))))))))))))))))))))))))))))))))))))))))
            cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_WordFromInt (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  let cv0 :=
    cv_if
      (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (cv.Num 2) (cv.Num 1);
  let cv1 := cv_data_to_word_encode_header cv_c (cv.Num 11) cv0;
  cv_if (cv_ispair cv1)
    (cv.Pair
      (cv_if (cv_eq cv0 (cv.Num 1))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                                (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv_data_to_word_LoadBignum cv_c (cv.Num 1) (cv.Num 3) (cv_data_to_word_adjust_var cv_v1))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))))))))))))))
            (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv.Num 3))))
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_data_to_word_adjust_var cv_v1)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                (cv.Pair
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                                (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv.Pair (cv.Num 0) (cv.Num 31)))))))
                          (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv.Num 3) (cv.Num 5))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 1)))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 5)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv_asm_arch_bytes
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv.Num 0))))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 7)
                                      (cv_data_to_word_ShiftVar
                                        (cv_asm_arch_width_bits
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                        (cv.Num 1) (cv.Num 3)
                                        (cv_sub
                                          (cv_asm_arch_width_bits
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 7)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 10)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                          (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest
                                                            (cv.Num 5) (cv.Num 9))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1)))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair (cv.Num 5)
                                                                  (cv.Pair (cv.Num 4)
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                                                          (cv.Num 0)))))))
                                                              (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1)
                                                                cv_dest (cv.Num 5) (cv.Num 9)))))))))))
                                            (cv.Pair (cv.Num 10)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair (cv.Num 4)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv_mul (cv.Num 2)
                                                                            (cv_asm_arch_bytes
                                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                cv_c))))
                                                                        (cv.Num 0))))))))
                                                          (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest
                                                            (cv.Num 5) (cv.Num 9))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Num 1))))
                                                              (cv.Pair (cv.Num 9)
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 4)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv_mul (cv.Num 2)
                                                                                    (cv_asm_arch_bytes
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv_c))))
                                                                                (cv.Num 0))))))))
                                                                  (cv.Pair (cv.Num 9)
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 5)
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 4)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv_int_neg (cv.Num 1)))
                                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                                                                  (cv.Num 0)))))))
                                                                      (cv.Pair (cv.Num 9)
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair (cv.Num 4)
                                                                                (cv.Pair (cv.Num 4)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv_int_neg (cv.Num 1)))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1) (cv.Num 9))
                                                                                      (cv.Num 0)))))))
                                                                          (cv.Pair (cv.Num 9)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 5)
                                                                                    (cv.Pair (cv.Num 15)
                                                                                      (cv.Pair (cv.Num 11)
                                                                                        (cv.Pair (cv.Num 5)
                                                                                          (cv.Num 13)))))))
                                                                              (cv.Pair (cv.Num 9)
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair (cv.Num 5)
                                                                                        (cv.Pair (cv.Num 19)
                                                                                          (cv.Pair (cv.Num 11)
                                                                                            (cv.Pair (cv.Num 9)
                                                                                              (cv.Num 13)))))))
                                                                                  (cv_data_to_word_WriteWord64_on_32
                                                                                    cv_c (cv_snd cv1) cv_dest
                                                                                    (cv.Num 15)
                                                                                    (cv.Num
                                                                                      19))))))))))))))))))))))))))))))))))))))))
      cv_l)
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_b cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_WordFromWord cv_b cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv_if cv_b
      (cv$Pair
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv_if
                                                (cv_eq (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)
                                                   (cv$Num 0)) (cv_mul (cv$Num 2) (cv_asm_arch_bytes (cv$Num 0)))
                                                (cv_asm_arch_bytes
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                          (cv$Num 0))))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 255)) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                 (cv_data_to_word_ShiftVar
                                    (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    (cv$Num 0) (cv$Num 1) (cv$Num 1)))))))))) cv_l)
      (let
         cv0 =
           cv_if (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
             (cv$Num 2) (cv$Num 1);
         cv1 = cv_data_to_word_encode_header cv_c (cv$Num 11) cv0
       in
         cv_if (cv_ispair cv1)
           (cv_if (cv_eq cv0 (cv$Num 1))
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 5)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                      (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                       (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv$Num 3)))) cv_l)
              (cv$Pair
                 (cv$Pair (cv$Num 9)
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 5)
                             (cv$Pair (cv$Num 5)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                      (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                       (cv$Pair (cv$Num 9)
                          (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))
                             (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv$Num 5) (cv$Num 3))))))
                 cv_l)) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_WordFromWord (cv_b : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv_if cv_b
    (cv.Pair
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_if
                                (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv.Num 0))
                                (cv_mul (cv.Num 2) (cv_asm_arch_bytes (cv.Num 0)))
                                (cv_asm_arch_bytes
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 255)) (cv.Num 0)))))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                      (cv_data_to_word_ShiftVar
                        (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv.Num 0) (cv.Num 1) (cv.Num 1))))))))))
      cv_l)
    (let cv0 :=
      cv_if
        (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
          (cv.Num 64))
        (cv.Num 2) (cv.Num 1);
    let cv1 := cv_data_to_word_encode_header cv_c (cv.Num 11) cv0;
    cv_if (cv_ispair cv1)
      (cv_if (cv_eq cv0 (cv.Num 1))
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Num 0) (cv.Num 1)))))))
              (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv.Num 3))))
          cv_l)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Num 0) (cv.Num 1)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
                  (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv.Num 5) (cv.Num 3))))))
          cv_l))
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))

/- HOL4: ∀cv_opw cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_WordOpW64 cv_opw cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_if (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
      (let
         cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 1)
       in
         cv_if (cv_ispair cv0)
           (cv$Pair
              (cv$Pair (cv$Num 9)
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 4)
                             (cv$Pair
                                (cv_if (cv_lt (cv$Num 1) cv_opw)
                                   (cv_if (cv_lt (cv$Num 2) cv_opw)
                                      (cv_if (cv_lt (cv$Num 3) cv_opw) (cv$Num 1) (cv$Num 0)) (cv$Num 4))
                                   (cv_if (cv_lt (cv$Num 0) cv_opw) (cv$Num 3) (cv$Num 2)))
                                (cv$Pair
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 0)
                                                     (cv_asm_arch_bytes
                                                        (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                  (cv$Num 0))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair
                                                  (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 0)
                                                        (cv_asm_arch_bytes
                                                           (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                     (cv$Num 0)))))) (cv$Num 0)))))))
                    (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv$Num 3)))) cv_l)
           (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l))
      (let
         cv0 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv$Num 2)
       in
         cv_if (cv_ispair cv0)
           (cv$Pair
              (cv$Pair (cv$Num 9)
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                    (cv$Pair (cv$Num 9)
                       (cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 11)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 0)
                                                        (cv_asm_arch_bytes
                                                           (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                     (cv$Num 0))))))))
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 13)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 4)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 0)
                                                              (cv_mul (cv$Num 2)
                                                                 (cv_asm_arch_bytes
                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                       cv_c)))) (cv$Num 0))))))))
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 21)
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 4)
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv_asm_arch_bytes
                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c))) (cv$Num 0))))))))
                                            (cv$Pair (cv$Num 9)
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 23)
                                                        (cv$Pair (cv$Num 3)
                                                           (cv$Pair (cv$Num 4)
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 0)
                                                                          (cv_mul (cv$Num 2)
                                                                             (cv_asm_arch_bytes
                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                   cv_c)))) (cv$Num 0))))))))
                                                  (cv$Pair (cv$Num 9)
                                                     (cv$Pair (cv_data_to_word_WordOp64_on_32 cv_opw)
                                                        (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest
                                                           (cv$Num 33) (cv$Num 31)))))))))))))))) cv_l)
           (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_WordOpW64 (cv_opw : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if
    (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
    (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 1);
    cv_if (cv_ispair cv0)
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair
                    (cv_if (cv_lt (cv.Num 1) cv_opw)
                      (cv_if (cv_lt (cv.Num 2) cv_opw) (cv_if (cv_lt (cv.Num 3) cv_opw) (cv.Num 1) (cv.Num 0))
                        (cv.Num 4))
                      (cv_if (cv_lt (cv.Num 0) cv_opw) (cv.Num 3) (cv.Num 2)))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_asm_arch_bytes
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                  (cv.Num 0))))))
                        (cv.Num 0)))))))
            (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv.Num 3))))
        cv_l)
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))
    (let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv.Num 2);
    cv_if (cv_ispair cv0)
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 11)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_asm_arch_bytes
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 13)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv_mul (cv.Num 2)
                                          (cv_asm_arch_bytes
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                      (cv.Num 0))))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 21)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 23)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_mul (cv.Num 2)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))))
                                              (cv.Num 0))))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair (cv_data_to_word_WordOp64_on_32 cv_opw)
                                    (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest (cv.Num 33)
                                      (cv.Num 31))))))))))))))))
        cv_l)
      (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l))

/- HOL4: ∀cv_opw cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_WordOpW8 cv_opw cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (let
               cv0 = cv_data_to_word_lookup_word_op cv_opw
             in
               cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                 (let
                    cv1 =
                      cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv$Num 9)
                  in
                    cv$Pair (cv$Num 5)
                      (cv$Pair (cv$Num 1)
                         (cv$Pair
                            (cv$Pair (cv$Num 5)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair
                                     (cv$Pair (cv$Num 4)
                                        (cv$Pair (cv_snd cv0)
                                           (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                              (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))
                                                 (cv$Num 0))))) (cv$Pair (cv$Num 0) cv1)))) (cv$Pair (cv$Num 0) cv1))))
                 (cv_if (cv_ispair cv0)
                    (cv$Pair (cv$Num 4)
                       (cv$Pair (cv_snd cv0)
                          (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Num 0))))) (cv$Num 0)))))
      cv_l -/
def cv_data_to_word_assign_WordOpW8 (cv_opw : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (let cv0 := cv_data_to_word_lookup_word_op cv_opw;
        cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
          (let cv1 :=
            cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
              (cv.Num 9);
          cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 1)
              (cv.Pair
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv_snd cv0)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                            (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))
                      (cv.Pair (cv.Num 0) cv1))))
                (cv.Pair (cv.Num 0) cv1))))
          (cv_if (cv_ispair cv0)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv_snd cv0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))
            (cv.Num 0)))))
    cv_l

/- HOL4: ∀cv_sh cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_WordShiftVarW64 cv_sh cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (let
         cv0 =
           cv_data_to_word_encode_header cv_c (cv$Num 11)
             (cv_if
                (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
                (cv$Num 2) (cv$Num 1))
       in
         cv_if (cv_ispair cv0)
           (cv_if
              (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
              (cv$Pair (cv$Num 9)
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                    (cv$Pair (cv$Num 9)
                       (cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 11)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv_asm_arch_bytes
                                                     (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                               (cv$Num 0))))))))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 13)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 0)
                                                        (cv_mul (cv$Num 2)
                                                           (cv_asm_arch_bytes
                                                              (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                                     (cv$Num 0))))))))
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 17)
                                            (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 21)
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 4)
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv_asm_arch_bytes
                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c))) (cv$Num 0))))))))
                                            (cv$Pair (cv$Num 9)
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 23)
                                                        (cv$Pair (cv$Num 3)
                                                           (cv$Pair (cv$Num 4)
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 17))
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 0)
                                                                          (cv_mul (cv$Num 2)
                                                                             (cv_asm_arch_bytes
                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                   cv_c)))) (cv$Num 0))))))))
                                                  (cv$Pair (cv$Num 9)
                                                     (cv$Pair (cv_data_to_word_WordShiftVar64_on_32 cv_sh)
                                                        (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest
                                                           (cv$Num 33) (cv$Num 31))))))))))))))))
              (cv$Pair (cv$Num 9)
                 (cv$Pair (cv_data_to_word_LoadWord64 cv_c (cv$Num 3) (cv_data_to_word_adjust_var cv_v1))
                    (cv$Pair (cv$Num 9)
                       (cv$Pair (cv_data_to_word_LoadWord64 cv_c (cv$Num 5) (cv_data_to_word_adjust_var cv_v2))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair (cv_data_to_word_WordShiftVar64 cv_sh)
                                (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv$Num 3)))))))))
           (cv_data_to_word_GiveUp (cv$Num 0))) cv_l -/
def cv_data_to_word_assign_WordShiftVarW64 (cv_sh : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (let cv0 :=
      cv_data_to_word_encode_header cv_c (cv.Num 11)
        (cv_if
          (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
            (cv.Num 64))
          (cv.Num 2) (cv.Num 1));
    cv_if (cv_ispair cv0)
      (cv_if
        (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
          (cv.Num 64))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 11)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv_asm_arch_bytes
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv.Num 0))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 13)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_mul (cv.Num 2)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 17) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 21)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 23)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 17))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_mul (cv.Num 2)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))))
                                              (cv.Num 0))))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair (cv_data_to_word_WordShiftVar64_on_32 cv_sh)
                                    (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv0) cv_dest (cv.Num 33)
                                      (cv.Num 31))))))))))))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv_data_to_word_LoadWord64 cv_c (cv.Num 3) (cv_data_to_word_adjust_var cv_v1))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv_data_to_word_LoadWord64 cv_c (cv.Num 5) (cv_data_to_word_adjust_var cv_v2))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv_data_to_word_WordShiftVar64 cv_sh)
                    (cv_data_to_word_WriteWord64 cv_c (cv_snd cv0) cv_dest (cv.Num 3)))))))))
      (cv_data_to_word_GiveUp (cv.Num 0)))
    cv_l

/- HOL4: ∀cv_sh cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_WordShiftVarW8 cv_sh cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv_if (cv_eq cv_sh (cv$Num 3))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7)) (cv$Num 0)))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 8))))))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                        (cv_data_to_word_ShiftW8
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) cv_sh
                           (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1)) (cv$Pair (cv$Num 1) (cv$Num 1)))))))))
      cv_l -/
def cv_data_to_word_assign_WordShiftVarW8 (cv_sh : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv_if (cv_eq cv_sh (cv.Num 3))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7)) (cv.Num 0)))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 8))))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                (cv_data_to_word_ShiftW8
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) cv_sh
                  (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1)) (cv.Pair (cv.Num 1) (cv.Num 1)))))))))
    cv_l

/- HOL4: ∀cv_sh cv_n cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_WordShiftW64 cv_sh cv_n cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    (let
       cv0 =
         cv_if (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
           (cv$Num 2) (cv$Num 1);
       cv1 = cv_data_to_word_encode_header cv_c (cv$Num 11) cv0
     in
       cv_if (cv_ispair cv1)
         (cv$Pair
            (cv_if (cv_eq cv0 (cv$Num 1))
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv_data_to_word_LoadWord64 cv_c (cv$Num 3) (cv_data_to_word_adjust_var cv_v1))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 3)
                                 (cv_data_to_word_ShiftVar
                                    (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    cv_sh (cv$Num 3) cv_n)))
                           (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv$Num 3))))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 11)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv_asm_arch_bytes
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                (cv$Num 0))))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 13)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv_mul (cv$Num 2)
                                                            (cv_asm_arch_bytes
                                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                                      (cv$Num 0))))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv_data_to_word_WordShift64_on_32 cv_sh cv_n)
                                       (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv$Num 33)
                                          (cv$Num 31))))))))))) cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_WordShiftW64 (cv_sh : cv) (cv_n : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  let cv0 :=
    cv_if
      (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (cv.Num 2) (cv.Num 1);
  let cv1 := cv_data_to_word_encode_header cv_c (cv.Num 11) cv0;
  cv_if (cv_ispair cv1)
    (cv.Pair
      (cv_if (cv_eq cv0 (cv.Num 1))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv_data_to_word_LoadWord64 cv_c (cv.Num 3) (cv_data_to_word_adjust_var cv_v1))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv_data_to_word_ShiftVar
                      (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      cv_sh (cv.Num 3) cv_n)))
                (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv.Num 3))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 11)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv_asm_arch_bytes
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv.Num 0))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 13)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_mul (cv.Num 2)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv_data_to_word_WordShift64_on_32 cv_sh cv_n)
                        (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv.Num 33) (cv.Num 31)))))))))))
      cv_l)
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_sh cv_n cv_c cv_secn cv_l cv_dest cv_names cv_v1.
    cv_data_to_word_assign_WordShiftW8 cv_sh cv_n cv_c cv_secn cv_l cv_dest cv_names cv_v1 =
    cv$Pair
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv_data_to_word_adjust_var cv_dest)
            (cv_if (cv_lt (cv$Num 1) cv_sh)
               (cv_if (cv_lt (cv$Num 2) cv_sh)
                  (let
                     cv0 = cv_mod cv_n (cv$Num 8)
                   in
                     cv$Pair (cv$Num 4)
                       (cv$Pair (cv$Num 3)
                          (cv$Pair
                             (cv$Pair (cv$Num 5)
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair
                                      (cv_data_to_word_ShiftVar
                                         (cv_asm_arch_width_bits
                                            (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                         (cv_data_to_word_adjust_var cv_v1) (cv_add cv0 (cv$Num 1)))
                                      (cv$Pair (cv$Num 0) (cv$Num 1)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair
                                         (cv_data_to_word_ShiftVar
                                            (cv_asm_arch_width_bits
                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 0)
                                            (cv_data_to_word_adjust_var cv_v1)
                                            (cv_sub
                                               (cv_sub
                                                  (cv_asm_arch_width_bits
                                                     (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                  (cv$Num 1)) cv0))
                                         (cv$Pair (cv$Num 0)
                                            (cv_sub
                                               (cv_asm_arch_width_bits
                                                  (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 9))))))
                                (cv$Num 0)))))
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                                      (cv$Pair (cv$Num 0)
                                                         (cv_sub
                                                            (cv_asm_arch_width_bits
                                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                            (cv$Num 9))))))
                                             (cv$Pair (cv$Num 0) (cv_min cv_n (cv$Num 8))))))
                                    (cv$Pair (cv$Num 0)
                                       (cv_sub
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 8))))))
                           (cv$Pair (cv$Num 0) (cv$Num 1))))))
               (cv_if (cv_lt (cv$Num 0) cv_sh)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv$Pair (cv$Num 0) (cv_add (cv_min cv_n (cv$Num 8)) (cv$Num 1))))))
                           (cv$Pair (cv$Num 0) (cv$Num 1)))))
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv$Pair (cv$Num 0)
                                       (cv_add
                                          (cv_sub
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 9))
                                          (cv_min cv_n (cv$Num 8)))))))
                           (cv$Pair (cv$Num 0)
                              (cv_sub
                                 (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                 (cv$Num 9)))))))))) cv_l -/
def cv_data_to_word_assign_WordShiftW8 (cv_sh : cv) (cv_n : cv) (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv_data_to_word_adjust_var cv_dest)
        (cv_if (cv_lt (cv.Num 1) cv_sh)
          (cv_if (cv_lt (cv.Num 2) cv_sh)
            (let cv0 := cv_mod cv_n (cv.Num 8);
            cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 3)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv_data_to_word_ShiftVar
                          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv.Num 1) (cv_data_to_word_adjust_var cv_v1) (cv_add cv0 (cv.Num 1)))
                        (cv.Pair (cv.Num 0) (cv.Num 1)))))
                  (cv.Pair
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 0) (cv_data_to_word_adjust_var cv_v1)
                            (cv_sub
                              (cv_sub
                                (cv_asm_arch_width_bits
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                (cv.Num 1))
                              cv0))
                          (cv.Pair (cv.Num 0)
                            (cv_sub
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 9))))))
                    (cv.Num 0)))))
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                                    (cv.Pair (cv.Num 0)
                                      (cv_sub
                                        (cv_asm_arch_width_bits
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                        (cv.Num 9))))))
                              (cv.Pair (cv.Num 0) (cv_min cv_n (cv.Num 8))))))
                        (cv.Pair (cv.Num 0)
                          (cv_sub
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 8))))))
                  (cv.Pair (cv.Num 0) (cv.Num 1))))))
          (cv_if (cv_lt (cv.Num 0) cv_sh)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Num 0) (cv_add (cv_min cv_n (cv.Num 8)) (cv.Num 1))))))
                  (cv.Pair (cv.Num 0) (cv.Num 1)))))
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))
                        (cv.Pair (cv.Num 0)
                          (cv_add
                            (cv_sub
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 9))
                            (cv_min cv_n (cv.Num 8)))))))
                  (cv.Pair (cv.Num 0)
                    (cv_sub
                      (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv.Num 9))))))))))
    cv_l

/- HOL4: ∀cv_l cv_dest cv_test cv_v1 cv_v2.
    cv_data_to_word_assign_WordTest cv_l cv_dest cv_test cv_v1 cv_v2 =
    cv$Pair
      (cv_if (cv_ispair cv_test)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_test)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 1) (cv_snd cv_test))
               (cv_if (cv_lt (cv$Num 2) (cv_snd cv_test)) (cv$Num 0)
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv_data_to_word_adjust_var cv_v2)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_v1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))
               (cv_if (cv_lt (cv$Num 0) (cv_snd cv_test)) (cv$Num 0)
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_v2))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_v2))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))) cv_l -/
def cv_data_to_word_assign_WordTest (cv_l : cv) (cv_dest : cv) (cv_test : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv_if (cv_ispair cv_test)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_test)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_snd cv_test))
          (cv_if (cv_lt (cv.Num 2) (cv_snd cv_test)) (cv.Num 0)
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_data_to_word_adjust_var cv_v2)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_v1))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
          (cv_if (cv_lt (cv.Num 0) (cv_snd cv_test)) (cv.Num 0)
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_v2))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv_data_to_word_adjust_var cv_v1)
            (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_v2))
              (cv.Pair
                (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
    cv_l

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v.
    cv_data_to_word_assign_WordToInt cv_c cv_secn cv_l cv_dest cv_names cv_v =
    (let
       cv0 =
         cv_if (cv_lt (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 64))
           (cv$Num 2) (cv$Num 1);
       cv1 = cv_data_to_word_encode_header cv_c (cv$Num 3) cv0
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_eq cv0 (cv$Num 1))
            (cv$Pair
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv_data_to_word_LoadWord64 cv_c (cv$Num 3) (cv_data_to_word_adjust_var cv_v))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 0) (cv$Num 62)))))))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                         (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                          (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv$Num 3)))))))))))
               cv_l)
            (let
               cv2 = cv_data_to_word_encode_header cv_c (cv$Num 3) (cv$Num 1)
             in
               cv_if (cv_ispair cv2)
                 (cv$Pair
                    (cv$Pair (cv$Num 9)
                       (cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))))
                          (cv$Pair (cv$Num 9)
                             (cv$Pair
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 13)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 0)
                                                        (cv_asm_arch_bytes
                                                           (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                     (cv$Num 0))))))))
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv$Num 11)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 4)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 15))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 0)
                                                              (cv_mul (cv$Num 2)
                                                                 (cv_asm_arch_bytes
                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                       cv_c)))) (cv$Num 0))))))))
                                      (cv$Pair (cv$Num 10)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv$Num 13)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                  (cv$Pair
                                                     (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest
                                                        (cv$Num 13) (cv$Num 11))
                                                     (cv$Pair (cv$Num 9)
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 3)
                                                              (cv$Pair (cv$Num 1)
                                                                 (cv$Pair (cv$Num 5)
                                                                    (cv$Pair (cv$Num 1)
                                                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                                                          (cv$Pair (cv$Num 0) (cv$Num 30)))))))
                                                           (cv$Pair (cv$Num 10)
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv$Pair (cv$Num 1)
                                                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                       (cv$Pair
                                                                          (cv$Pair (cv$Num 3)
                                                                             (cv$Pair
                                                                                (cv_data_to_word_adjust_var cv_dest)
                                                                                (cv$Pair (cv$Num 5)
                                                                                   (cv$Pair (cv$Num 0)
                                                                                      (cv$Pair
                                                                                         (cv$Pair (cv$Num 1) (cv$Num 11))
                                                                                         (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                                                          (cv_data_to_word_WriteWord32_on_32 cv_c
                                                                             (cv_snd cv2) cv_dest (cv$Num 11))))))))))))))))))))
                    cv_l) (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)))
         (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_assign_WordToInt (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v : cv) : cv :=
  let cv0 :=
    cv_if
      (cv_lt (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 64))
      (cv.Num 2) (cv.Num 1);
  let cv1 := cv_data_to_word_encode_header cv_c (cv.Num 3) cv0;
  cv_if (cv_ispair cv1)
    (cv_if (cv_eq cv0 (cv.Num 1))
      (cv.Pair
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv_data_to_word_LoadWord64 cv_c (cv.Num 3) (cv_data_to_word_adjust_var cv_v))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 62)))))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                          (cv_data_to_word_WriteWord64 cv_c (cv_snd cv1) cv_dest (cv.Num 3)))))))))))
        cv_l)
      (let cv2 := cv_data_to_word_encode_header cv_c (cv.Num 3) (cv.Num 1);
      cv_if (cv_ispair cv2)
        (cv.Pair
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 15) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 13)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 11)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 15))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_mul (cv.Num 2)
                                        (cv_asm_arch_bytes
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                    (cv.Num 0))))))))
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 13)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                              (cv.Pair
                                (cv_data_to_word_WriteWord64_on_32 cv_c (cv_snd cv1) cv_dest (cv.Num 13) (cv.Num 11))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 5)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                                              (cv.Pair (cv.Num 0) (cv.Num 30)))))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv_data_to_word_adjust_var cv_dest)
                                                  (cv.Pair (cv.Num 5)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                                                        (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                                              (cv_data_to_word_WriteWord32_on_32 cv_c (cv_snd cv2) cv_dest
                                                (cv.Num 11))))))))))))))))))))
          cv_l)
        (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_assign_XorByte cv_c cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv$Pair
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv_data_to_word_SmallLsr (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 3)))
                                 (cv_sub
                                    (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    (cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv_asm_arch_bytes
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                (cv$Num 0)))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv_asm_arch_bytes
                                                            (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                      (cv$Num 0)))))))
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Num 0))
                                                   (cv$Pair
                                                      (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                                      (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 36))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Num 0)))) (cv$Num 0))))))))))))))))
      (cv_add cv_l (cv$Num 1)) -/
def cv_data_to_word_assign_XorByte (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v2))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv_data_to_word_SmallLsr (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 3)))
                      (cv_sub
                        (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_asm_arch_bytes
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv.Num 0)))))))
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 8)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Num 0))
                                  (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                                    (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 36))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 0))))
                                  (cv.Num 0))))))))))))))))
    (cv_add cv_l (cv.Num 1))

/- HOL4: ∀cv_c cv_secn cv_l cv_dest cv_op cv_args cv_names.
    cv_data_to_word_assign cv_c cv_secn cv_l cv_dest cv_op cv_args cv_names =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                              (cv_data_to_word_assign_UpdateThunk (cv_snd (cv_snd cv_op)) cv_c cv_l cv_dest
                                 (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                        (cv$Pair (cv$Num 0) cv_l))
                     (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                           (cv_data_to_word_assign_AllocThunk (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                              (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))) (cv$Pair (cv$Num 0) cv_l))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_op)))
                           (cv_data_to_word_assign_MutCons cv_c cv_l cv_dest (cv_fst (cv_snd (cv_snd cv_op))) cv_args)
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_BoundsCheckByte cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_snd (cv_snd cv_op)) (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                 (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_StringCmp cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst (cv_snd (cv_snd cv_op))) (cv_snd (cv_snd (cv_snd cv_op)))
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))
                           (cv_data_to_word_assign_CopyByte cv_c cv_secn cv_l cv_dest cv_names cv_args)))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                           (cv_data_to_word_assign_CopyWord cv_c cv_secn cv_l cv_dest cv_names cv_args)
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args)))))
                                          (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_ScanByte cv_c cv_secn cv_l cv_dest cv_names
                                             (cv_snd (cv_snd cv_op)) (cv_fst cv_args) (cv_fst (cv_snd cv_args))
                                             (cv_fst (cv_snd (cv_snd cv_args)))
                                             (cv_fst (cv_snd (cv_snd (cv_snd cv_args)))))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_ispair cv_args)
                           (cv_if (cv_ispair (cv_snd cv_args))
                              (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_RefByte cv_c cv_secn cv_l cv_dest cv_names
                                    (cv_snd (cv_snd cv_op)) (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                              (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 26) (cv_snd cv_op))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_ConfigGC cv_c cv_secn cv_l cv_dest cv_names
                                             (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_FinaliseCons cv_l cv_dest (cv_fst cv_args)))
                                    (cv$Pair (cv$Num 0) cv_l)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_Update cv_c cv_l cv_dest (cv_fst cv_args)
                                             (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                                       (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_lt (cv$Num 20) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 21) (cv_snd cv_op))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_BoundsCheckBit cv_c cv_secn cv_l cv_dest cv_names
                                             (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_BoundsCheckArray cv_c cv_secn cv_l cv_dest cv_names
                                             (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_XorByte cv_c cv_secn cv_l cv_dest cv_names
                                          (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                 (cv$Pair (cv$Num 0) cv_l)))) (cv$Pair (cv$Num 0) cv_l))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 9) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 10) (cv_snd cv_op))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
                                             (cv$Pair (cv$Num 0) cv_l)
                                             (cv_data_to_word_assign_UpdateBit cv_c cv_l cv_dest (cv_fst cv_args)
                                                (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                                          (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_DerefBit cv_c cv_l cv_dest (cv_fst cv_args)
                                             (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_UpdateByte cv_c cv_l cv_dest (cv_fst cv_args)
                                             (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                                       (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_DerefByte cv_c cv_l cv_dest (cv_fst cv_args)
                                          (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                 (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_RefArray cv_c cv_secn cv_l cv_dest cv_names
                                          (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                 (cv$Pair (cv$Num 0) cv_l))))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_LengthByte cv_c cv_secn cv_l cv_dest cv_names
                                          (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))
                                 (cv_if (cv_ispair cv_args)
                                    (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_Length cv_c cv_secn cv_l cv_dest cv_names
                                          (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_El cv_c cv_l cv_dest (cv_fst cv_args)
                                          (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                                 (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_lt (cv$Num 0) (cv_snd cv_op))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_Update cv_c cv_l cv_dest (cv_fst cv_args)
                                             (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                                       (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                              (cv_data_to_word_assign_Ref cv_c cv_secn cv_l cv_dest cv_names cv_args)))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                           (cv_data_to_word_assign_SetGlobal cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest (cv_fst cv_args)))
                        (cv$Pair (cv$Num 0) cv_l))
                     (cv_data_to_word_assign_Global cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                        (cv_if (cv_ispair cv_args)
                           (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                              (cv_data_to_word_assign_SetGlobalsPtr cv_c cv_l cv_dest (cv_fst cv_args)))
                           (cv$Pair (cv$Num 0) cv_l))
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 2) (cv$Num 9)))) cv_l))
                     (cv$Pair (cv$Num 0) cv_l)))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_op)))
                              (cv_data_to_word_assign_Build cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_EqualConst (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest
                                       cv_names (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))) (cv$Pair (cv$Num 0) cv_l))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_op)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_FromList cv_c cv_secn cv_l cv_dest cv_names
                                          (cv_snd (cv_snd cv_op)) (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                              (cv_data_to_word_assign_ConsExtend cv_c cv_secn cv_l cv_dest cv_names
                                 (cv_snd (cv_snd cv_op)) cv_args))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_BoolTest cv_l cv_dest (cv_snd (cv_snd cv_op))
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_op)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_TagEq cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_snd (cv_snd cv_op)) (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_LenEq cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_snd (cv_snd cv_op)) (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_TagLenEq cv_c cv_secn cv_l cv_dest cv_names
                                    (cv_fst (cv_snd (cv_snd cv_op))) (cv_snd (cv_snd (cv_snd cv_op))) (cv_fst cv_args)))
                              (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_ElemAt cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest
                                    (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))
                           (cv_data_to_word_assign_Cons cv_c cv_l cv_dest (cv_snd (cv_snd cv_op)) cv_args))))
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 14) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_PtrEq cv_l cv_dest (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_PolyCompare cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Equal cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_ListAppend cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))))
                     (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_BoundsCheckBlock cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_BoolNot cv_l cv_dest (cv_fst cv_args)))
                              (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_ispair cv_args)
                           (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                              (cv_data_to_word_assign_LengthBlock cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                           (cv$Pair (cv$Num 0) cv_l)))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_op)))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                                          (cv_data_to_word_assign_FP_top (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l
                                             cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))
                                             (cv_fst (cv_snd (cv_snd cv_args))))) (cv$Pair (cv$Num 0) cv_l))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_FP_bop (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest
                                          cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_FP_uop (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest
                                    cv_names (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_FP_cmp (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest
                                       cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                 (cv_data_to_word_assign_WordFromWord (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest
                                    cv_names (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_WordTest cv_l cv_dest (cv_snd (cv_snd (cv_snd cv_op)))
                                       (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                              (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_WordShiftVarW64 (cv_snd (cv_snd (cv_snd cv_op))) cv_c
                                          cv_secn cv_l cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_WordShiftVarW8 (cv_snd (cv_snd (cv_snd cv_op))) cv_c
                                          cv_secn cv_l cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_WordShiftW64 (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_WordShiftW8 (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) cv_c cv_secn cv_l cv_dest cv_names
                                       (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l)))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_WordOpW64 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn
                                          cv_l cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                              (cv_if (cv_ispair cv_args)
                                 (cv_if (cv_ispair (cv_snd cv_args))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                       (cv_data_to_word_assign_WordOpW8 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn
                                          cv_l cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                    (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                     (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                           (cv_data_to_word_assign_WordToInt cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                        (cv$Pair (cv$Num 0) cv_l))
                     (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                           (cv_data_to_word_assign_WordFromInt cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                        (cv$Pair (cv$Num 0) cv_l))))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_ispair cv_args)
                           (cv_if (cv_ispair (cv_snd cv_args))
                              (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Smallnum cv_c cv_secn (cv_snd (cv_snd cv_op)) cv_l cv_dest
                                       cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                                 (cv_data_to_word_assign_Smallnum cv_c cv_secn (cv_snd (cv_snd cv_op)) cv_l cv_dest
                                    cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l))
                           (cv$Pair (cv$Num 0) cv_l))
                        (cv_if (cv_ispair cv_args)
                           (cv_if (cv_ispair (cv_snd cv_args)) (cv$Pair (cv$Num 0) cv_l)
                              (cv_data_to_word_assign_IsSmallnum
                                 (cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv_snd (cv_snd cv_op)) cv_l
                                 cv_dest (cv_fst cv_args))) (cv$Pair (cv$Num 0) cv_l)))
                     (cv_data_to_word_assign_Const (cv_snd (cv_snd cv_op)) cv_l cv_dest))
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_op)) (cv$Pair (cv$Num 0) cv_l)
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_LessEq cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Less cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Mod cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))))
                     (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Div cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Mult cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_op))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Sub cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
                           (cv_if (cv_ispair cv_args)
                              (cv_if (cv_ispair (cv_snd cv_args))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                                    (cv_data_to_word_assign_Add cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                                       (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)))))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
               (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv$Pair (cv$Num 0) cv_l)
                        (cv_data_to_word_assign_FFI (cv_snd cv_op) cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                           (cv_fst (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l))
               (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv_snd cv_op))) cv_l))))
      (cv_if (cv_ispair cv_args)
         (cv_if (cv_ispair (cv_snd cv_args))
            (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv$Pair (cv$Num 0) cv_l)
                  (cv_data_to_word_assign_Install cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                     (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args))))) (cv$Pair (cv$Num 0) cv_l))
            (cv$Pair (cv$Num 0) cv_l)) (cv$Pair (cv$Num 0) cv_l)) -/
def cv_data_to_word_assign (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_op : cv) (cv_args : cv) (cv_names : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_ispair cv_args)
                (cv_if (cv_ispair (cv_snd cv_args))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                    (cv_data_to_word_assign_UpdateThunk (cv_snd (cv_snd cv_op)) cv_c cv_l cv_dest (cv_fst cv_args)
                      (cv_fst (cv_snd cv_args))))
                  (cv.Pair (cv.Num 0) cv_l))
                (cv.Pair (cv.Num 0) cv_l))
              (cv_if (cv_ispair cv_args)
                (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                  (cv_data_to_word_assign_AllocThunk (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                    (cv_fst cv_args)))
                (cv.Pair (cv.Num 0) cv_l)))
            (cv.Pair (cv.Num 0) cv_l))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_op)))
                  (cv_data_to_word_assign_MutCons cv_c cv_l cv_dest (cv_fst (cv_snd (cv_snd cv_op))) cv_args)
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_BoundsCheckByte cv_c cv_secn cv_l cv_dest cv_names
                          (cv_snd (cv_snd cv_op)) (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_StringCmp cv_c cv_secn cv_l cv_dest cv_names
                          (cv_fst (cv_snd (cv_snd cv_op))) (cv_snd (cv_snd (cv_snd cv_op))) (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_data_to_word_assign_CopyByte cv_c cv_secn cv_l cv_dest cv_names cv_args)))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op)))
                  (cv_data_to_word_assign_CopyWord cv_c cv_secn cv_l cv_dest cv_names cv_args)
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_args))))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_ScanByte cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                              (cv_fst cv_args) (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))
                              (cv_fst (cv_snd (cv_snd (cv_snd cv_args))))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_RefByte cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                        (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv.Pair (cv.Num 0) cv_l))))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 25) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 26) (cv_snd cv_op))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_ConfigGC cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                              (cv_fst (cv_snd cv_args))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_FinaliseCons cv_l cv_dest (cv_fst cv_args)))
                        (cv.Pair (cv.Num 0) cv_l)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_Update cv_c cv_l cv_dest (cv_fst cv_args) (cv_fst (cv_snd cv_args))
                              (cv_fst (cv_snd (cv_snd cv_args)))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_lt (cv.Num 20) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 21) (cv_snd cv_op))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_BoundsCheckBit cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                              (cv_fst (cv_snd cv_args))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_BoundsCheckArray cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                              (cv_fst (cv_snd cv_args))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_XorByte cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                            (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))))
                (cv.Pair (cv.Num 0) cv_l))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 9) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 10) (cv_snd cv_op))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                              (cv_data_to_word_assign_UpdateBit cv_c cv_l cv_dest (cv_fst cv_args)
                                (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                            (cv.Pair (cv.Num 0) cv_l))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_DerefBit cv_c cv_l cv_dest (cv_fst cv_args)
                              (cv_fst (cv_snd cv_args))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_UpdateByte cv_c cv_l cv_dest (cv_fst cv_args)
                              (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_DerefByte cv_c cv_l cv_dest (cv_fst cv_args)
                            (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_RefArray cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                            (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_LengthByte cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv_if (cv_ispair cv_args)
                        (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_Length cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                        (cv.Pair (cv.Num 0) cv_l)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_El cv_c cv_l cv_dest (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_lt (cv.Num 0) (cv_snd cv_op))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_Update cv_c cv_l cv_dest (cv_fst cv_args) (cv_fst (cv_snd cv_args))
                              (cv_fst (cv_snd (cv_snd cv_args)))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_data_to_word_assign_Ref cv_c cv_secn cv_l cv_dest cv_names cv_args)))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_ispair cv_args)
                (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                  (cv_data_to_word_assign_SetGlobal cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest (cv_fst cv_args)))
                (cv.Pair (cv.Num 0) cv_l))
              (cv_data_to_word_assign_Global cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                    (cv_data_to_word_assign_SetGlobalsPtr cv_c cv_l cv_dest (cv_fst cv_args)))
                  (cv.Pair (cv.Num 0) cv_l))
                (cv.Pair
                  (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 2) (cv.Num 9))))
                  cv_l))
              (cv.Pair (cv.Num 0) cv_l)))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_op)))
                    (cv_data_to_word_assign_Build cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_EqualConst (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                          (cv_fst cv_args)))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv.Pair (cv.Num 0) cv_l))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_op)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_FromList cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                            (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_data_to_word_assign_ConsExtend cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                      cv_args))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_BoolTest cv_l cv_dest (cv_snd (cv_snd cv_op)) (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_op)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_TagEq cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                          (cv_fst cv_args)))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_LenEq cv_c cv_secn cv_l cv_dest cv_names (cv_snd (cv_snd cv_op))
                          (cv_fst cv_args)))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_TagLenEq cv_c cv_secn cv_l cv_dest cv_names
                        (cv_fst (cv_snd (cv_snd cv_op))) (cv_snd (cv_snd (cv_snd cv_op))) (cv_fst cv_args)))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_ElemAt cv_c (cv_snd (cv_snd cv_op)) cv_l cv_dest (cv_fst cv_args)))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_data_to_word_assign_Cons cv_c cv_l cv_dest (cv_snd (cv_snd cv_op)) cv_args))))
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 14) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_PtrEq cv_l cv_dest (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_PolyCompare cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Equal cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_ListAppend cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))))
              (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 7) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_BoundsCheckBlock cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_BoolNot cv_l cv_dest (cv_fst cv_args)))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                    (cv_data_to_word_assign_LengthBlock cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                  (cv.Pair (cv.Num 0) cv_l)))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_op)))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                            (cv_data_to_word_assign_FP_top (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                              (cv_fst cv_args) (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
                          (cv.Pair (cv.Num 0) cv_l))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_FP_bop (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                            (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_FP_uop (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                        (cv_fst cv_args)))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_FP_cmp (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                          (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                      (cv_data_to_word_assign_WordFromWord (cv_snd (cv_snd cv_op)) cv_c cv_secn cv_l cv_dest cv_names
                        (cv_fst cv_args)))
                    (cv.Pair (cv.Num 0) cv_l))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_WordTest cv_l cv_dest (cv_snd (cv_snd (cv_snd cv_op))) (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_WordShiftVarW64 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn cv_l
                            cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_WordShiftVarW8 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn cv_l
                            cv_dest cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_WordShiftW64 (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) cv_c cv_secn cv_l cv_dest cv_names
                          (cv_fst cv_args)))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_WordShiftW8 (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) cv_c cv_secn cv_l cv_dest cv_names
                          (cv_fst cv_args)))
                      (cv.Pair (cv.Num 0) cv_l)))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_WordOpW64 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn cv_l cv_dest
                            cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv_if (cv_ispair cv_args)
                      (cv_if (cv_ispair (cv_snd cv_args))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                          (cv_data_to_word_assign_WordOpW8 (cv_snd (cv_snd (cv_snd cv_op))) cv_c cv_secn cv_l cv_dest
                            cv_names (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                        (cv.Pair (cv.Num 0) cv_l))
                      (cv.Pair (cv.Num 0) cv_l))))))
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
              (cv_if (cv_ispair cv_args)
                (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                  (cv_data_to_word_assign_WordToInt cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                (cv.Pair (cv.Num 0) cv_l))
              (cv_if (cv_ispair cv_args)
                (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                  (cv_data_to_word_assign_WordFromInt cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)))
                (cv.Pair (cv.Num 0) cv_l))))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Smallnum cv_c cv_secn (cv_snd (cv_snd cv_op)) cv_l cv_dest cv_names
                          (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                      (cv_data_to_word_assign_Smallnum cv_c cv_secn (cv_snd (cv_snd cv_op)) cv_l cv_dest cv_names
                        (cv_fst cv_args) (cv_fst (cv_snd cv_args))))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv.Pair (cv.Num 0) cv_l))
                (cv_if (cv_ispair cv_args)
                  (cv_if (cv_ispair (cv_snd cv_args)) (cv.Pair (cv.Num 0) cv_l)
                    (cv_data_to_word_assign_IsSmallnum
                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv_snd (cv_snd cv_op)) cv_l
                      cv_dest (cv_fst cv_args)))
                  (cv.Pair (cv.Num 0) cv_l)))
              (cv_data_to_word_assign_Const (cv_snd (cv_snd cv_op)) cv_l cv_dest))
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 7) (cv_snd cv_op)) (cv.Pair (cv.Num 0) cv_l)
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_LessEq cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Less cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Mod cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))))
              (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Div cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Mult cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_op))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Sub cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l))
                  (cv_if (cv_ispair cv_args)
                    (cv_if (cv_ispair (cv_snd cv_args))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                        (cv_data_to_word_assign_Add cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                          (cv_fst (cv_snd cv_args))))
                      (cv.Pair (cv.Num 0) cv_l))
                    (cv.Pair (cv.Num 0) cv_l)))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
          (cv_if (cv_ispair cv_args)
            (cv_if (cv_ispair (cv_snd cv_args))
              (cv_if (cv_ispair (cv_snd (cv_snd cv_args))) (cv.Pair (cv.Num 0) cv_l)
                (cv_data_to_word_assign_FFI (cv_snd cv_op) cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
                  (cv_fst (cv_snd cv_args))))
              (cv.Pair (cv.Num 0) cv_l))
            (cv.Pair (cv.Num 0) cv_l))
          (cv.Pair (cv.Pair (cv.Num 20) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv_snd cv_op))) cv_l))))
    (cv_if (cv_ispair cv_args)
      (cv_if (cv_ispair (cv_snd cv_args))
        (cv_if (cv_ispair (cv_snd (cv_snd cv_args)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_args)))) (cv.Pair (cv.Num 0) cv_l)
            (cv_data_to_word_assign_Install cv_c cv_secn cv_l cv_dest cv_names (cv_fst cv_args)
              (cv_fst (cv_snd cv_args)) (cv_fst (cv_snd (cv_snd cv_args)))))
          (cv.Pair (cv.Num 0) cv_l))
        (cv.Pair (cv.Num 0) cv_l))
      (cv.Pair (cv.Num 0) cv_l))

/- HOL4: ∀cv_secn cv_p cv_l cv_c.
    cv_data_to_word_comp cv_c cv_secn cv_l cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                  (cv_data_to_word_force_thunk cv_c cv_secn cv_l (cv_fst (cv_snd cv_p)) (cv_fst (cv_snd (cv_snd cv_p)))
                     (cv_snd (cv_snd (cv_snd cv_p))))
                  (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv_adjust_vars (cv_snd cv_p)))) cv_l))
               (cv$Pair (cv$Pair (cv$Num 14) (cv_data_to_word_adjust_var (cv_snd cv_p))) cv_l))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
               (let
                  cv0 = cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
                  cv1 =
                    cv_if
                      (cv_sub
                         (cv_exp (cv$Num 2)
                            (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                         (cv_mul (cv_fst (cv_snd cv_p)) cv0)) (cv_mul (cv_fst (cv_snd cv_p)) cv0)
                      (cv_int_neg (cv$Num 1))
                in
                  cv$Pair
                    (cv$Pair (cv$Num 9)
                       (cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 4)
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 0)) (cv$Num 0)))))))
                          (cv$Pair (cv$Num 10)
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Pair (cv$Num 1) cv1)
                                      (cv$Pair
                                         (cv_data_to_word_list_Seq
                                            (cv$Pair
                                               (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
                                                  (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p))))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) cv1)))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 12)
                                                        (cv$Pair (cv$Num 1)
                                                           (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p)))))
                                                     (cv$Pair
                                                        (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
                                                           (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p))))
                                                        (cv$Num 0)))))) (cv$Num 0)))))))) cv_l)
               (let
                  cv0 = cv_data_to_word_comp cv_c cv_secn cv_l (cv_fst (cv_snd (cv_snd cv_p)))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_data_to_word_comp cv_c cv_secn (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_p)))
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair
                            (cv$Pair (cv$Num 10)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_p)))
                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))))
                            (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (let
                  cv0 = cv_data_to_word_comp cv_c cv_secn cv_l (cv_fst (cv_snd cv_p))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_data_to_word_comp cv_c cv_secn (cv_snd cv0) (cv_snd (cv_snd cv_p))
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1)) (cv$Num 0))
                    (cv$Num 0))
               (cv_data_to_word_assign cv_c cv_secn cv_l (cv_fst (cv_snd cv_p)) (cv_fst (cv_snd (cv_snd cv_p)))
                  (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
               (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                     (let
                        cv0 =
                          cv$Pair (cv$Num 1)
                            (cv$Pair (cv_adjust_vars (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                               (cv$Pair (cv_data_to_word_adjust_sets (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                  (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l))))
                      in
                        cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                             (let
                                cv1 =
                                  cv_data_to_word_comp cv_c cv_secn (cv_add cv_l (cv$Num 2))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                              in
                                cv_if (cv_ispair cv1)
                                  (let
                                     cv2 =
                                       cv$Pair (cv$Num 1)
                                         (cv$Pair
                                            (cv_data_to_word_adjust_var
                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                            (cv$Pair (cv_fst cv1) (cv$Pair cv_secn (cv_add cv_l (cv$Num 1)))))
                                   in
                                     cv$Pair
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair cv0
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                (cv$Pair (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))) cv2))))
                                       (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
                          (cv$Pair
                             (cv$Pair (cv$Num 8)
                                (cv$Pair cv0
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                      (cv$Pair (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0)))))
                             (cv_add cv_l (cv$Num 1)))) (cv$Num 0))
                  (cv$Pair
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))))
                                 (cv$Num 0))))) cv_l))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_p)))
                              (cv_data_to_word_adjust_var (cv_snd (cv_snd cv_p)))) (cv$Num 0)))) cv_l))))
      (cv_if (cv_lt (cv$Num 0) cv_p) (cv$Pair (cv$Num 18) cv_l) (cv$Pair (cv$Num 0) cv_l)) -/
def cv_data_to_word_comp (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
            (cv_data_to_word_force_thunk cv_c cv_secn cv_l (cv_fst (cv_snd cv_p)) (cv_fst (cv_snd (cv_snd cv_p)))
              (cv_snd (cv_snd (cv_snd cv_p))))
            (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv_adjust_vars (cv_snd cv_p)))) cv_l))
          (cv.Pair (cv.Pair (cv.Num 14) (cv_data_to_word_adjust_var (cv_snd cv_p))) cv_l))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
          (let cv0 := cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
          let cv1 :=
            cv_if
              (cv_sub
                (cv_exp (cv.Num 2)
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                (cv_mul (cv_fst (cv_snd cv_p)) cv0))
              (cv_mul (cv_fst (cv_snd cv_p)) cv0) (cv_int_neg (cv.Num 1));
          cv.Pair
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Num 0)))))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) cv1)
                        (cv.Pair
                          (cv_data_to_word_list_Seq
                            (cv.Pair
                              (cv_data_to_word_SilentFFI cv_c (cv.Num 3)
                                (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p))))
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) cv1)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 12)
                                    (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p)))))
                                  (cv.Pair
                                    (cv_data_to_word_SilentFFI cv_c (cv.Num 3)
                                      (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_p))))
                                    (cv.Num 0))))))
                          (cv.Num 0))))))))
            cv_l)
          (let cv0 := cv_data_to_word_comp cv_c cv_secn cv_l (cv_fst (cv_snd (cv_snd cv_p)));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_data_to_word_comp cv_c cv_secn (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_p)));
            cv_if (cv_ispair cv1)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_p)))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))))
                (cv_snd cv1))
              (cv.Num 0))
            (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (let cv0 := cv_data_to_word_comp cv_c cv_secn cv_l (cv_fst (cv_snd cv_p));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_data_to_word_comp cv_c cv_secn (cv_snd cv0) (cv_snd (cv_snd cv_p));
            cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
              (cv.Num 0))
            (cv.Num 0))
          (cv_data_to_word_assign cv_c cv_secn cv_l (cv_fst (cv_snd cv_p)) (cv_fst (cv_snd (cv_snd cv_p)))
            (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
          (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
              (let cv0 :=
                cv.Pair (cv.Num 1)
                  (cv.Pair (cv_adjust_vars (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                    (cv.Pair (cv_data_to_word_adjust_sets (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                      (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l))));
              cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                  (let cv1 :=
                    cv_data_to_word_comp cv_c cv_secn (cv_add cv_l (cv.Num 2))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))));
                  cv_if (cv_ispair cv1)
                    (let cv2 :=
                      cv.Pair (cv.Num 1)
                        (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                          (cv.Pair (cv_fst cv1) (cv.Pair cv_secn (cv_add cv_l (cv.Num 1)))));
                    cv.Pair
                      (cv.Pair (cv.Num 8)
                        (cv.Pair cv0
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                            (cv.Pair (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))) cv2))))
                      (cv_snd cv1))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair cv0
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                        (cv.Pair (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0)))))
                  (cv_add cv_l (cv.Num 1))))
              (cv.Num 0))
            (cv.Pair
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_adjust_vars (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))))
                      (cv.Num 0)))))
              cv_l))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_p)))
                    (cv_data_to_word_adjust_var (cv_snd (cv_snd cv_p))))
                  (cv.Num 0))))
            cv_l))))
    (cv_if (cv_lt (cv.Num 0) cv_p) (cv.Pair (cv.Num 18) cv_l) (cv.Pair (cv.Num 0) cv_l))

/- HOL4: ∀cv_c cv_v.
    cv_data_to_word_compile_part cv_c cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv$Pair (cv_fst cv_v)
               (cv$Pair (cv_add (cv_fst (cv_snd cv_v)) (cv$Num 1))
                  (cv$Pair (cv_fst (cv_data_to_word_comp cv_c (cv_fst cv_v) (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v)))))
                     (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_data_to_word_compile_part (cv_c : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv.Pair (cv_fst cv_v)
          (cv.Pair (cv_add (cv_fst (cv_snd cv_v)) (cv.Num 1))
            (cv.Pair (cv_fst (cv_data_to_word_comp cv_c (cv_fst cv_v) (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v)))))
              (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c.
    cv_data_to_word_Compare_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
               (cv$Pair
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv$Num 4)))))
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                             (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                             (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))))))))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv$Num 2)))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                                            (cv$Pair (cv$Num 15)
                                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                            (cv$Pair (cv$Num 15)
                                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))))))))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 11) (cv_data_to_word_real_addr cv_c (cv$Num 2))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 11)))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 13) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 13)))))
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv_sub
                                                                                    (cv_asm_arch_width_bits
                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c))
                                                                                    (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                       cv_c))))))))
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 5)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_sub
                                                                                          (cv_asm_arch_width_bits
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c))
                                                                                          (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                             cv_c))))))))
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 4)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Num 11))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 5)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Num
                                                                                                                           6))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv_asm_arch_shift
                                                                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                              cv_c))))))
                                                                                                            (cv$Num 0)))))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 4)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     13))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        5)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Num
                                                                                                                                 6))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv_asm_arch_shift
                                                                                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                    cv_c))))))
                                                                                                                  (cv$Num
                                                                                                                     0)))))))
                                                                                                (cv$Pair (cv$Num 10)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
                                                                                                               (cv$Num
                                                                                                                  16))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     8)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Num
                                                                                                                              18))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    6)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       2)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Num
                                                                                                                                          0)))))
                                                                                                                           (cv$Num
                                                                                                                              0)))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     8)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Num
                                                                                                                              18))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    6)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       4)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Num
                                                                                                                                          0)))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))))))))))
                                                                                    (cv$Pair (cv$Num 10)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 16))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     16))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        10)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              6)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    8))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       9)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             15)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       9)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   2))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             15)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    2))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              15)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv$Num
                                                                                                                                    0)))))))))))
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     16))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    0))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              15)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv$Num
                                                                                                                                    0))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        10)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              6)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    8))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       9)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   2))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             15)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       9)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             15)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))))))))))))))))))))))))))))))))))))))))))))) -/
def cv_data_to_word_Compare_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
          (cv.Pair
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv.Num 4)))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                        (cv.Pair
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                              (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                              (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))))))))))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv.Num 2)))))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                                        (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                        (cv.Pair (cv.Num 15)
                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))))))))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 11) (cv_data_to_word_real_addr cv_c (cv.Num 2))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 11)))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 13) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 13)))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair (cv.Num 5)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                    (cv.Pair (cv.Num 0)
                                                      (cv_sub
                                                        (cv_asm_arch_width_bits
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                            cv_c))
                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                          cv_c))))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 8)
                                                  (cv.Pair (cv.Num 5)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                                        (cv.Pair (cv.Num 0)
                                                          (cv_sub
                                                            (cv_asm_arch_width_bits
                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                cv_c))
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                              cv_c))))))))
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 4)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 5)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv_asm_arch_shift
                                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                    cv_c))))))
                                                                        (cv.Num 0)))))))
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 4)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 5)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv_asm_arch_shift
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv_c))))))
                                                                            (cv.Num 0)))))))
                                                                (cv.Pair (cv.Num 10)
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 18))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 6)
                                                                                      (cv.Pair (cv.Num 2)
                                                                                        (cv.Pair (cv.Num 4)
                                                                                          (cv.Num 0)))))
                                                                                  (cv.Num 0)))))
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 18))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 6)
                                                                                      (cv.Pair (cv.Num 4)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Num 0)))))
                                                                                  (cv.Num 0))))))))))))))
                                                        (cv.Pair (cv.Num 10)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 10)
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 10)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 6)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 0) (cv.Num 8))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 9)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 0))))
                                                                                          (cv.Pair (cv.Num 15)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Num 0))))))
                                                                                      (cv.Pair (cv.Num 9)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 2))))
                                                                                          (cv.Pair (cv.Num 15)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Num 0)))))))))))
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 3)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 0) (cv.Num 2))))
                                                                                (cv.Pair (cv.Num 15)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Num 0)))))))))))
                                                                  (cv.Pair (cv.Num 10)
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 3)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                                                (cv.Pair (cv.Num 15)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                                                            (cv.Pair (cv.Num 10)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 6)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 0) (cv.Num 8))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 9)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 2))))
                                                                                          (cv.Pair (cv.Num 15)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Num 0))))))
                                                                                      (cv.Pair (cv.Num 9)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 0))))
                                                                                          (cv.Pair (cv.Num 15)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Num
                                                                                                  0)))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_Compare1_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
               (cv$Pair
                  (cv$Pair (cv$Num 9)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))))
                        (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 6)))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv_asm_arch_bytes
                                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                    cv_c))) (cv$Num 0)))))))
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_asm_arch_bytes
                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c))) (cv$Num 0)))))))
                                                               (cv$Pair (cv$Num 8)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 18))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 6) (cv$Num 0)))))
                                                                           (cv$Num 0)))))))))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                                  (cv$Pair (cv$Num 15)
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                                                  (cv$Pair (cv$Num 15)
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))))))))))))))))))))))) -/
def cv_data_to_word_Compare1_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
          (cv.Pair
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))))
                (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 6)))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9))
                            (cv.Pair
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv_asm_arch_bytes
                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                        cv_c)))
                                                  (cv.Num 0)))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_asm_arch_bytes
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                            cv_c)))
                                                      (cv.Num 0)))))))
                                          (cv.Pair (cv.Num 8)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 18))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Num 0)))))
                                                  (cv.Num 0)))))))))))
                              (cv.Pair (cv.Num 10)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                            (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                                            (cv.Pair (cv.Num 15)
                                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_ByteCopyWords_code cv_c =
    (let
       cv0 = cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)
     in
       cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Pair (cv$Pair (cv$Num 0) cv0) (cv$Num 0))))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv_int_mul (cv$Num 2) cv0)) (cv$Num 0))))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 1)))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                   (cv$Pair (cv$Pair (cv$Num 0) cv0) (cv$Num 0))))) (cv$Num 3)))
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv_int_mul (cv$Num 2) cv0)) (cv$Num 0)))))
                                          (cv$Num 5))))))))))))) -/
def cv_data_to_word_ByteCopyWords_code (cv_c : cv) : cv :=
  let cv0 := cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c);
  cv.Pair (cv.Num 9)
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Pair (cv.Pair (cv.Num 0) cv0) (cv.Num 0))))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_int_mul (cv.Num 2) cv0)) (cv.Num 0))))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 1)))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 6)
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Pair (cv.Pair (cv.Num 0) cv0) (cv.Num 0)))))
                          (cv.Num 3)))
                      (cv.Pair (cv.Num 6)
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv_int_mul (cv.Num 2) cv0)) (cv.Num 0)))))
                          (cv.Num 5))))))))))))

end backend_word_cv
