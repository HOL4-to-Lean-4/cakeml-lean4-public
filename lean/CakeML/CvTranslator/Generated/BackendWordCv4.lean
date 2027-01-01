import CakeML.CvTranslator.Generated.BackendWordCv3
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


/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf =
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
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 17) (cv$Num 0))))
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
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 17) (cv$Num 1))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 6))
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 6)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 17) (cv$Num 1))))
                                                            (cv$Pair (cv$Num 7)
                                                               (cv$Pair (cv$Num 5)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_stackLang_list_Seq
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 6)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Num 1))))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 0))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 7)
                                                                                             (cv$Pair (cv$Num 3)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Num 3))
                                                                                                      (cv$Pair
                                                                                                         (cv_stackLang_list_Seq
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
                                                                                                                              1)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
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
                                                                                                                        (cv$Num
                                                                                                                           0))))))
                                                                                                         (cv_stackLang_list_Seq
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
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv_sub
                                                                                                                                          (cv_asm_arch_width_bits
                                                                                                                                             cv_aw)
                                                                                                                                          (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                                                             cv_conf)))))))))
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
                                                                                                                                       1)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             1)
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
                                                                                                                                                                     0)))))))))))))))))))))))))
                                                                                          (cv$Num 0))))))))))))))))))
                                       (cv$Num 0)))))))))))) -/
def cv_stack_alloc_word_gen_gc_partial_move_code (cv_aw : cv) (cv_conf : cv) : cv :=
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
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 17) (cv.Num 0))))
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
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 17) (cv.Num 1))))
                        (cv.Pair
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 6))
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 6)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 17) (cv.Num 1))))
                                        (cv.Pair (cv.Num 7)
                                          (cv.Pair (cv.Num 5)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                                (cv.Pair (cv.Num 0)
                                                  (cv_stackLang_list_Seq
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Num 6)))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))))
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
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Num 2))))))))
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
                                                                              (cv_stack_alloc_clear_top_inst cv_aw
                                                                                (cv.Num 5)
                                                                                (cv_sub
                                                                                  (cv_data_to_word_small_shift_length
                                                                                    cv_conf)
                                                                                  (cv.Num 1)))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Pair (cv.Num 5)
                                                                                          (cv.Pair (cv.Num 5)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 1))))))))
                                                                                (cv.Num 0))))))
                                                                      (cv_stackLang_list_Seq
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
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv_sub
                                                                                            (cv_asm_arch_width_bits
                                                                                              cv_aw)
                                                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                                              cv_conf)))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv.Pair (cv.Num 1)
                                                                                            (cv.Num 1))))))))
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
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Num 1))))))))
                                                                                    (cv.Pair
                                                                                      (cv_stack_alloc_memcpy_code cv_aw)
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
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv_asm_arch_shift
                                                                                                          cv_aw))))))))
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Pair (cv.Num 2)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 2)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Num
                                                                                                            0))))))))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 2)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair (cv.Num 3)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 4)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Num
                                                                                                              4))))))))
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
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Num
                                                                                                              0))))))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 1)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 2)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 3)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  4)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    4))))))))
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
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      0)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        4)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          4)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            6))))))))
                                                                                                            (cv.Num
                                                                                                              0)))))))))))))))))))))))))
                                                            (cv.Num 0))))))))))))))))))
                          (cv.Num 0))))))))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_partial_move_list_code cv_aw cv_conf =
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
                              (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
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
def cv_stack_alloc_word_gen_gc_partial_move_list_code (cv_aw : cv) (cv_conf : cv) : cv :=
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
                    (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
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
    cv_stack_alloc_word_gen_gc_partial_move_data_code cv_aw cv_conf =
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
                                                      (cv$Pair
                                                         (cv_stack_alloc_word_gen_gc_partial_move_list_code cv_aw
                                                            cv_conf) (cv$Num 0)))))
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
def cv_stack_alloc_word_gen_gc_partial_move_data_code (cv_aw : cv) (cv_conf : cv) : cv :=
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
                                    (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_list_code cv_aw cv_conf)
                                      (cv.Num 0)))))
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
    cv_stack_alloc_word_gen_gc_partial_move_ref_list_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 9)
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
                                 (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_list_code cv_aw cv_conf) (cv$Num 0))))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_partial_move_ref_list_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 9)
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
                      (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_list_code cv_aw cv_conf) (cv.Num 0))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gen_gc_partial_move_bitmap_code cv_aw cv_conf =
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
                                             (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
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
def cv_stack_alloc_word_gen_gc_partial_move_bitmap_code (cv_aw : cv) (cv_conf : cv) : cv :=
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
                              (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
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
    cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code cv_aw cv_conf =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 7) (cv$Num 9)))
                           (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_bitmap_code cv_aw cv_conf)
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
def cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 7) (cv.Num 9)))
                  (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_bitmap_code cv_aw cv_conf)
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
    cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code cv_aw cv_conf =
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
                                 (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code cv_aw cv_conf)
                                    (cv$Pair (cv$Pair (cv$Num 28) (cv$Pair (cv$Num 9) (cv$Num 8))) (cv$Num 0)))))))
                     (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code (cv_aw : cv) (cv_conf : cv) : cv :=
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
                      (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code cv_aw cv_conf)
                        (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8))) (cv.Num 0)))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_word_gc_code cv_aw cv_conf =
    (let
       cv0 = cv_data_to_word_recordtype.config.seldef.gc_kind cv_conf
     in
       cv_if (cv_ispair cv0)
         (cv_stack_alloc_word_gc_partial_or_full (cv_snd cv0)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 1)))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Num 12)))
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Num 1)))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Num 6)))
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 0)) (cv$Num 4)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 1)) (cv$Num 5)))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Num 3)))
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Num 9)))
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Num 7)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 6)
                                                                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 3))))))))
                                                   (cv$Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
                                                      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 5)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 5)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 8)
                                                                              (cv$Pair (cv$Num 8)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv_data_to_word_shift_length
                                                                                       cv_conf))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 8)
                                                                                 (cv$Pair (cv$Num 8)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv_asm_arch_shift cv_aw))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 9) (cv$Num 6)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 9))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 10) (cv$Num 8)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 8) (cv$Num 0))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 28)
                                                                                    (cv$Pair (cv$Num 9) (cv$Num 8)))
                                                                                 (cv$Pair
                                                                                    (cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code
                                                                                       cv_aw cv_conf)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 8) (cv$Num 6)))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 9)
                                                                                                (cv$Num 3)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 9)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     8))))))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 8)
                                                                                                      (cv$Num 1)))
                                                                                                (cv$Pair
                                                                                                   (cv_stack_alloc_word_gen_gc_partial_move_ref_list_code
                                                                                                      cv_aw cv_conf)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 8)
                                                                                                            (cv$Num 7)))
                                                                                                      (cv$Pair
                                                                                                         (cv_stack_alloc_word_gen_gc_partial_move_data_code
                                                                                                            cv_aw
                                                                                                            cv_conf)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     2)
                                                                                                                  (cv$Num
                                                                                                                     7)))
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
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Num
                                                                                                                                       3))))))))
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
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Num
                                                                                                                                          2))))))))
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
                                                                                                                                    1)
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
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Num
                                                                                                                                 12)))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Num
                                                                                                                                    6)))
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
                                                                                                                                 (cv_stack_alloc_memcpy_code
                                                                                                                                    cv_aw)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                3)))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   8)
                                                                                                                                                (cv$Num
                                                                                                                                                   1)))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      2)
                                                                                                                                                   (cv$Num
                                                                                                                                                      2)))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv_stack_alloc_SetNewTrigger
                                                                                                                                                   cv_aw
                                                                                                                                                   (cv$Num
                                                                                                                                                      8)
                                                                                                                                                   (cv$Num
                                                                                                                                                      3)
                                                                                                                                                   (cv_snd
                                                                                                                                                      cv0))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         1)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  17)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0))
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)))
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     17)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     1))
                                                                                                                                                               (cv$Num
                                                                                                                                                                  1)))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  2)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     1)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     8)))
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
                                                                                                                                                                                 8)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    8)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0)
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3))))))))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           7)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           6)))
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
                                                                                                                                                                                             7))))))))
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              3)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 12)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 3)))
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)))))))))))))))))))))))))))))))))))))))))))))))))))))
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 1)))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 0))))
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Num 7)))
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Num 3)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 3))))))))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 0)) (cv$Num 4)))
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 1)) (cv$Num 4)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 2)) (cv$Num 4)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 4)) (cv$Num 4)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 5)) (cv$Num 4)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 6)) (cv$Num 4)))
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Num 3)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 3)) (cv$Num 4)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Num 9)))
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
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                                                        (cv$Pair
                                                                           (cv_stack_alloc_word_gen_gc_move_code cv_aw
                                                                              cv_conf)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 9) (cv$Num 5)))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 7)
                                                                                                (cv$Pair (cv$Num 5)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 5))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 9) (cv$Num 7)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 7)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 7)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv_data_to_word_shift_length
                                                                                                               cv_conf))))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 7)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 7)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
                                                                                                               (cv_asm_arch_shift
                                                                                                                  cv_aw))))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 7)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     9))))))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Num 7)))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 7)
                                                                                                            (cv$Num 0))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 28)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 9)
                                                                                                            (cv$Num 8)))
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
                                                                                                                           8)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              7)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Num
                                                                                                                                 7))))))))
                                                                                                         (cv$Pair
                                                                                                            (cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code
                                                                                                               cv_aw
                                                                                                               cv_conf)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     2)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           17)
                                                                                                                        (cv$Num
                                                                                                                           2))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           8)
                                                                                                                        (cv$Num
                                                                                                                           7)))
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
                                                                                                                                       7)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          3)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             3))))))))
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
                                                                                                                                          7)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             7)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                8))))))))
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
                                                                                                                                       6))))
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
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Num
                                                                                                                                                      2))))))))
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
                                                                                                                                                   6)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      6)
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
                                                                                                                                                   3)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      7)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         7)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            6))))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv_stack_alloc_word_gen_gc_move_loop_code
                                                                                                                                          cv_aw
                                                                                                                                          cv_conf)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                2)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   6)))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   2)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      1)
                                                                                                                                                   (cv$Num
                                                                                                                                                      7)))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      2)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         2)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            17)
                                                                                                                                                         (cv$Num
                                                                                                                                                            2))))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         3)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            6)
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               7)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               2)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  3)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     3)))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     3)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        1)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2)))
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
                                                                                                                                                                                    8)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0)
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          3))))))))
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
                                                                                                                                                                                       8)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          8)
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
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 12)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 8)))
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv_stack_alloc_SetNewTrigger
                                                                                                                                                                              cv_aw
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 2)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 3)
                                                                                                                                                                              (cv_snd
                                                                                                                                                                                 cv0))
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    1)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       1)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          1)
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0))))
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             17)
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0))
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          1)))
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          3)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                17)
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                1))
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             1)))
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
                                                                                                                                                                                                1)))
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
                                                                                                                                                                                                   1)))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   3)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         17)
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         4))
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      1)))
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      3)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            17)
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            5))
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         1)))
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         3)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               17)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               6))
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            1)))
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            2)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               1)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               8)))
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               2)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  2)
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  2)))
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
                                                                                                                                                                                                                                    3))))))))
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     7)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        1)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           2)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 0)
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 1))
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    6)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          1)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             1)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                1)
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                1))))
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          32)
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          1))))
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 0))))))
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
         (cv_if (cv_lt (cv$Num 0) cv0)
            (cv_stackLang_list_Seq
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 1)))
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 0))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Num 7)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Num 9)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                          (cv$Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 5)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_data_to_word_shift_length cv_conf))))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 7)
                                                                        (cv$Pair (cv$Num 7)
                                                                           (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 9) (cv$Num 7)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 7)
                                                                              (cv$Pair (cv$Num 7)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 9))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 10) (cv$Num 7)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 7) (cv$Num 0))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 28)
                                                                           (cv$Pair (cv$Num 9) (cv$Num 8)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair (cv$Num 7)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 7))))))))
                                                                           (cv$Pair
                                                                              (cv_stack_alloc_word_gc_move_roots_bitmaps_code
                                                                                 cv_aw cv_conf)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 8) (cv$Num 7)))
                                                                                 (cv$Pair
                                                                                    (cv_stack_alloc_word_gc_move_loop_code
                                                                                       cv_aw cv_conf)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 6)))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 7)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 3)))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     2)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Num
                                                                                                                        1))))))))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 6)
                                                                                                         (cv$Num 1)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 7)
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 2)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 0)))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     8)))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Num
                                                                                                                        2)))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           2)
                                                                                                                        (cv$Num
                                                                                                                           2)))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           2)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Num
                                                                                                                              8)))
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
                                                                                                                                                8))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 7)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       2)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             1))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                6)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      1)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         1)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Num
                                                                                                                                                            1))))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      32)
                                                                                                                                                   (cv$Num
                                                                                                                                                      1))))
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))))))))))))))))))))))))))))))))))
            (cv_stackLang_list_Seq
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 1)))
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Num 6)))
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 2)))
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Num 2)))
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 2)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 6)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 1))))
                                                      (cv$Pair (cv$Num 32) (cv$Num 1))))))))) (cv$Num 0)))))))))) -/
def cv_stack_alloc_word_gc_code (cv_aw : cv) (cv_conf : cv) : cv :=
  let cv0 := backend_cv.cv_data_to_word_recordtype.config.seldef.gc_kind cv_conf;
  cv_if (cv_ispair cv0)
    (cv_stack_alloc_word_gc_partial_or_full (cv_snd cv0)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 1)))
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 12)))
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Num 1)))
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Num 6)))
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 0)) (cv.Num 4)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 1)) (cv.Num 5)))
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Num 3)))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Num 9)))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 7)))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                                (cv.Pair (cv_stack_alloc_word_gen_gc_partial_move_code cv_aw cv_conf)
                                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 5)))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 8)
                                                (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 8)
                                                  (cv.Pair (cv.Num 8)
                                                    (cv.Pair (cv.Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 8)
                                                    (cv.Pair (cv.Num 8)
                                                      (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 9) (cv.Num 6)))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 8)
                                                        (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 9))))))))
                                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 10) (cv.Num 8)))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 8) (cv.Num 0))))
                                                  (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8)))
                                                    (cv.Pair
                                                      (cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code cv_aw
                                                        cv_conf)
                                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 6)))
                                                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 9) (cv.Num 3)))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair (cv.Num 9)
                                                                        (cv.Pair (cv.Num 0) (cv.Num 8))))))))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 1)))
                                                              (cv.Pair
                                                                (cv_stack_alloc_word_gen_gc_partial_move_ref_list_code
                                                                  cv_aw cv_conf)
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 7)))
                                                                  (cv.Pair
                                                                    (cv_stack_alloc_word_gen_gc_partial_move_data_code
                                                                      cv_aw cv_conf)
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 2)
                                                                        (cv.Pair (cv.Num 2) (cv.Num 7)))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 1)
                                                                          (cv.Pair (cv.Num 2)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Num 3))))))))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Num 2))))))))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv_asm_arch_shift
                                                                                            cv_aw))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 3) (cv.Num 12)))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 1) (cv.Num 6)))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 1))))))))
                                                                                  (cv.Pair
                                                                                    (cv_stack_alloc_memcpy_code cv_aw)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 2)
                                                                                        (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 3)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 3)))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 2)
                                                                                            (cv.Pair (cv.Num 8)
                                                                                              (cv.Num 1)))
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Num 2)))
                                                                                            (cv.Pair
                                                                                              (cv_stack_alloc_SetNewTrigger
                                                                                                cv_aw (cv.Num 8)
                                                                                                (cv.Num 3) (cv_snd cv0))
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Pair (cv.Num 1)
                                                                                                      (cv.Num 0))))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 3)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 17)
                                                                                                        (cv.Num 0))
                                                                                                      (cv.Num 1)))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 3)
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 17)
                                                                                                          (cv.Num 1))
                                                                                                        (cv.Num 1)))
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 2)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 1)
                                                                                                          (cv.Num 8)))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 1)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  1)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    8)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      8)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        0)
                                                                                                                      (cv.Num
                                                                                                                        3))))))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 7)
                                                                                                              (cv.Num
                                                                                                                6)))
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      1)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        3)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            7))))))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  3)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    12)
                                                                                                                  (cv.Num
                                                                                                                    3)))
                                                                                                              (cv.Num
                                                                                                                0)))))))))))))))))))))))))))))))))))))))))))))))))))))
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 1)))
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 0))))
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 7)))
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 3)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 0)) (cv.Num 4)))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 1)) (cv.Num 4)))
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 2)) (cv.Num 4)))
                          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 4)) (cv.Num 4)))
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 5)) (cv.Num 4)))
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 6)) (cv.Num 4)))
                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 3)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 3)) (cv.Num 4)))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Num 9)))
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
                                                      (cv.Pair (cv.Num 8)
                                                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                              (cv.Pair (cv_stack_alloc_word_gen_gc_move_code cv_aw cv_conf)
                                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 5)))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 7)
                                                              (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 9) (cv.Num 7)))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 7)
                                                                  (cv.Pair (cv.Num 7)
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv_data_to_word_shift_length cv_conf))))))))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 7)
                                                                    (cv.Pair (cv.Num 7)
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv_asm_arch_shift cv_aw))))))))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 7)
                                                                      (cv.Pair (cv.Num 7)
                                                                        (cv.Pair (cv.Num 0) (cv.Num 9))))))))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 10) (cv.Num 7)))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 1)
                                                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Num 0))))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8)))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Num 2)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 8)
                                                                              (cv.Pair (cv.Num 7)
                                                                                (cv.Pair (cv.Num 0) (cv.Num 7))))))))
                                                                    (cv.Pair
                                                                      (cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code
                                                                        cv_aw cv_conf)
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 2)
                                                                            (cv.Pair (cv.Num 17) (cv.Num 2))))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 2)
                                                                            (cv.Pair (cv.Num 8) (cv.Num 7)))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 2)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv.Pair (cv.Num 7)
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Num 3))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 7)
                                                                                        (cv.Pair (cv.Num 7)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 8))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 17) (cv.Num 6))))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 3)
                                                                                          (cv.Pair (cv.Num 6)
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 2))))))))
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 2)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 1)
                                                                                            (cv.Pair (cv.Num 6)
                                                                                              (cv.Pair (cv.Num 6)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Num 1))))))))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 7)
                                                                                                (cv.Pair (cv.Num 7)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Num 6))))))))
                                                                                      (cv.Pair
                                                                                        (cv_stack_alloc_word_gen_gc_move_loop_code
                                                                                          cv_aw cv_conf)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 2)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 6)))
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 2)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Num 7)))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 2)
                                                                                                  (cv.Pair (cv.Num 17)
                                                                                                    (cv.Num 2))))
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 3)
                                                                                                  (cv.Pair (cv.Num 6)
                                                                                                    (cv.Num 1)))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 3)
                                                                                                    (cv.Pair (cv.Num 7)
                                                                                                      (cv.Num 0)))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 2)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num 0)))
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 3)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Num 3)))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 3)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 1)
                                                                                                            (cv.Num 2)))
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
                                                                                                                      8)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        3)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Num
                                                                                                                          3))))))))
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 1)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      1)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        8)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          8)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            1))))))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  3)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    12)
                                                                                                                  (cv.Num
                                                                                                                    8)))
                                                                                                              (cv.Pair
                                                                                                                (cv_stack_alloc_SetNewTrigger
                                                                                                                  cv_aw
                                                                                                                  (cv.Num
                                                                                                                    2)
                                                                                                                  (cv.Num
                                                                                                                    3)
                                                                                                                  (cv_snd
                                                                                                                    cv0))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      1)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        1)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          1)
                                                                                                                        (cv.Num
                                                                                                                          0))))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        3)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            17)
                                                                                                                          (cv.Num
                                                                                                                            0))
                                                                                                                        (cv.Num
                                                                                                                          1)))
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              17)
                                                                                                                            (cv.Num
                                                                                                                              1))
                                                                                                                          (cv.Num
                                                                                                                            1)))
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            3)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                17)
                                                                                                                              (cv.Num
                                                                                                                                2))
                                                                                                                            (cv.Num
                                                                                                                              1)))
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              3)
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  17)
                                                                                                                                (cv.Num
                                                                                                                                  3))
                                                                                                                              (cv.Num
                                                                                                                                1)))
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                3)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    17)
                                                                                                                                  (cv.Num
                                                                                                                                    4))
                                                                                                                                (cv.Num
                                                                                                                                  1)))
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  3)
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      17)
                                                                                                                                    (cv.Num
                                                                                                                                      5))
                                                                                                                                  (cv.Num
                                                                                                                                    1)))
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    3)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        17)
                                                                                                                                      (cv.Num
                                                                                                                                        6))
                                                                                                                                    (cv.Num
                                                                                                                                      1)))
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      2)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        1)
                                                                                                                                      (cv.Num
                                                                                                                                        8)))
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        2)
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          2)
                                                                                                                                        (cv.Num
                                                                                                                                          2)))
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          1)
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            2)
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Num
                                                                                                                                              0)
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                1)
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Num
                                                                                                                                                  2)
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    2)
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Num
                                                                                                                                                      0)
                                                                                                                                                    (cv.Num
                                                                                                                                                      3))))))))
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            7)
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Num
                                                                                                                                              1)
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                2)
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    0)
                                                                                                                                                  (cv.Num
                                                                                                                                                    1))
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Num
                                                                                                                                                      6)
                                                                                                                                                    (cv.Pair
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          1)
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            1)
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              1)
                                                                                                                                                            (cv.Num
                                                                                                                                                              1))))
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          32)
                                                                                                                                                        (cv.Num
                                                                                                                                                          1))))
                                                                                                                                                  (cv.Num
                                                                                                                                                    0))))))
                                                                                                                                        (cv.Num
                                                                                                                                          0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (cv_if (cv_lt (cv.Num 0) cv0)
      (cv_stackLang_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 1)))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0)))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 0))))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 7)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Num 9)))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                          (cv.Pair (cv_stack_alloc_word_gc_move_code cv_aw cv_conf)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 5)))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 1) (cv_data_to_word_shift_length cv_conf))))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 9) (cv.Num 7)))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 7)
                                                  (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 9))))))))
                                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 10) (cv.Num 7)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Num 0))))
                                            (cv.Pair (cv.Pair (cv.Num 28) (cv.Pair (cv.Num 9) (cv.Num 8)))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 8)
                                                          (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Num 7))))))))
                                                (cv.Pair (cv_stack_alloc_word_gc_move_roots_bitmaps_code cv_aw cv_conf)
                                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Num 7)))
                                                    (cv.Pair (cv_stack_alloc_word_gc_move_loop_code cv_aw cv_conf)
                                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 6)))
                                                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Num 7)))
                                                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Num 3)))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Num 2)
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 6) (cv.Num 1)))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 0)))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 0) (cv.Num 8)))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 1) (cv.Num 2)))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 2) (cv.Num 2)))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 1) (cv.Num 8)))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair (cv.Num 2)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 8))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 7)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 0) (cv.Num 1))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 6)
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Num 1))))
                                                                                              (cv.Pair (cv.Num 32)
                                                                                                (cv.Num 1))))
                                                                                          (cv.Num 0))))))
                                                                                (cv.Num
                                                                                  0))))))))))))))))))))))))))))))))))))))
      (cv_stackLang_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 1)))
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Num 6)))
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 2)))
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Num 2)))
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 2)))
                  (cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 6)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))
                                  (cv.Pair (cv.Num 32) (cv.Num 1)))))))))
                    (cv.Num 0)))))))))

/- HOL4: ∀cv_aw cv_c cv_prog.
    cv_stack_alloc_compile cv_aw cv_c cv_prog =
    cv$Pair
      (cv$Pair (cv$Num 4)
         (cv$Pair
            (cv$Pair (cv$Num 6) (cv$Pair (cv_stack_alloc_word_gc_code cv_aw cv_c) (cv$Pair (cv$Num 13) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))
               (cv$Pair (cv$Num 1) (cv$Num 0))))) (cv_MAP_prog_comp_2 cv_prog) -/
def cv_stack_alloc_compile (cv_aw : cv) (cv_c : cv) (cv_prog : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 4)
      (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_stack_alloc_word_gc_code cv_aw cv_c) (cv.Pair (cv.Num 13) (cv.Num 0))))
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0)))))
          (cv.Pair (cv.Num 1) (cv.Num 0)))))
    (cv_MAP_prog_comp_2 cv_prog)

/- HOL4: ∀cv_f cv_prog. cv_stack_names_compile cv_f cv_prog = cv_MAP_prog_comp cv_prog cv_f -/
def cv_stack_names_compile (cv_f : cv) (cv_prog : cv) : cv := cv_MAP_prog_comp cv_prog cv_f

/- HOL4: ∀cv_p.
    cv_stack_rawcall_seq_stack_alloc cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p)) (cv$Num 0)
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                        (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_fst (cv_snd cv_p))))
                           (cv_if (cv_lt (cv$Num 24) (cv_fst (cv_fst (cv_snd cv_p)))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 20) (cv_fst (cv_fst (cv_snd cv_p))))
                                 (cv_if (cv_lt (cv$Num 22) (cv_fst (cv_fst (cv_snd cv_p))))
                                    (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_fst (cv_snd cv_p)))) (cv$Num 0)
                                       (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_p))))) (cv$Num 0)) (cv$Num 0)))
                           (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0) -/
def cv_stack_rawcall_seq_stack_alloc (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p)) (cv.Num 0)
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                (cv_if (cv_lt (cv.Num 15) (cv_fst (cv_fst (cv_snd cv_p))))
                  (cv_if (cv_lt (cv.Num 24) (cv_fst (cv_fst (cv_snd cv_p)))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 20) (cv_fst (cv_fst (cv_snd cv_p))))
                      (cv_if (cv_lt (cv.Num 22) (cv_fst (cv_fst (cv_snd cv_p))))
                        (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_fst (cv_snd cv_p)))) (cv.Num 0)
                          (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_p)))))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_f.
    cv_stack_rawcall_collect_info cv_v cv_f =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_stack_rawcall_collect_info (cv_snd cv_v)
               (let
                  cv0 = cv_stack_rawcall_seq_stack_alloc (cv_fst (cv_snd (cv_fst cv_v)))
                in
                  cv_if (cv_ispair cv0) (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd cv0) cv_f) cv_f)) (cv$Num 0))
         (cv$Num 0)) cv_f -/
def cv_stack_rawcall_collect_info (cv_v : cv) (cv_f : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_stack_rawcall_collect_info (cv_snd cv_v)
          (let cv0 := cv_stack_rawcall_seq_stack_alloc (cv_fst (cv_snd (cv_fst cv_v)));
          cv_if (cv_ispair cv0) (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd cv0) cv_f) cv_f))
        (cv.Num 0))
      (cv.Num 0))
    cv_f

/- HOL4: ∀cv_prog.
    cv_stack_rawcall_compile cv_prog =
    (let cv0 = cv_stack_rawcall_collect_info cv_prog (cv$Num 0) in cv_MAP_lam_pair_CASE_lam_lam_pair'' cv_prog cv0) -/
def cv_stack_rawcall_compile (cv_prog : cv) : cv :=
  let cv0 := cv_stack_rawcall_collect_info cv_prog (cv.Num 0);
  cv_MAP_lam_pair_CASE_lam_lam_pair'' cv_prog cv0

/- HOL4: ∀cv_v cv_t cv_aw cv_a.
    cv_stack_remove_store_list_code cv_aw cv_a cv_t cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv$Pair (cv$Num 6)
            (cv$Pair
               (cv_stackLang_list_Seq
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_fst cv_v)) (cv$Pair cv_a (cv$Num 0))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair cv_a (cv$Pair cv_a (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                        (cv$Num 0)))) (cv_stack_remove_store_list_code cv_aw cv_a cv_t (cv_snd cv_v))))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv_stackLang_list_Seq
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair cv_t (cv_snd (cv_fst cv_v)))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair cv_t (cv$Pair cv_a (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair cv_a (cv$Pair cv_a (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv$Num 0))))) (cv_stack_remove_store_list_code cv_aw cv_a cv_t (cv_snd cv_v))))
            (cv$Num 0))) (cv$Num 0) -/
def cv_stack_remove_store_list_code (cv_aw : cv) (cv_a : cv) (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv.Pair (cv.Num 6)
        (cv.Pair
          (cv_stackLang_list_Seq
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_fst cv_v)) (cv.Pair cv_a (cv.Num 0))))))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair cv_a (cv.Pair cv_a (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                (cv.Num 0))))
          (cv_stack_remove_store_list_code cv_aw cv_a cv_t (cv_snd cv_v))))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv_stackLang_list_Seq
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair cv_t (cv_snd (cv_fst cv_v)))))
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair cv_t (cv.Pair cv_a (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair cv_a (cv.Pair cv_a (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                    (cv.Num 0)))))
            (cv_stack_remove_store_list_code cv_aw cv_a cv_t (cv_snd cv_v))))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_aw cv_k cv_xs.
    cv_stack_remove_init_memory cv_aw cv_k cv_xs =
    cv_stackLang_list_Seq
      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_asm_arch_bytes cv_aw))))
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 0) (cv$Num 0))))))))
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair cv_k (cv$Num 0))))))
                  (cv$Pair (cv_stack_remove_store_list_code cv_aw (cv_add cv_k (cv$Num 1)) (cv$Num 0) cv_xs) (cv$Num 0)))))) -/
def cv_stack_remove_init_memory (cv_aw : cv) (cv_k : cv) (cv_xs : cv) : cv :=
  cv_stackLang_list_Seq
    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_asm_arch_bytes cv_aw))))
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 0) (cv.Num 0))))))))
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Pair cv_k (cv.Num 0))))))
            (cv.Pair (cv_stack_remove_store_list_code cv_aw (cv_add cv_k (cv.Num 1)) (cv.Num 0) cv_xs) (cv.Num 0))))))

/- HOL4: ∀cv_aw cv_gen_gc cv_max_heap cv_k.
    cv_stack_remove_init_code cv_aw cv_gen_gc cv_max_heap cv_k =
    (let
       cv0 =
         cv_if (cv_lt (cv_mul cv_max_heap (cv_asm_arch_bytes cv_aw)) (cv_exp (cv$Num 2) (cv_asm_arch_width_bits cv_aw)))
           (cv_mul cv_max_heap (cv_asm_arch_bytes cv_aw)) (cv_int_neg (cv$Num 1))
     in
       cv_stackLang_list_Seq
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 4))))))))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_add (cv$Num 1) (cv_asm_arch_shift cv_aw)))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) (cv_mul (cv$Num 255) (cv_asm_arch_bytes cv_aw)))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 5))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                                                                  (cv$Num 0)))))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv_mul (cv$Num 255) (cv_asm_arch_bytes cv_aw)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 3))))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) cv0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 5)
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 6)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 2))))))))
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 3)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 5))))))))))
                                                                        (cv$Num 0))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv_add (cv_asm_arch_shift cv_aw)
                                                                                       (cv$Num 1)))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv_add (cv_asm_arch_shift cv_aw)
                                                                                          (cv$Num 1)))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 3))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 5)
                                                                                          (cv$Pair (cv$Num 5)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 2))))))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 5)
                                                                                             (cv$Pair (cv$Num 5)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 1))))))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv_add cv_k (cv$Num 2))
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 2))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Num 5))))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair cv_k
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 4))))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv_add cv_k
                                                                                                            (cv$Num 1))
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 3))))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv_add cv_k
                                                                                                               (cv$Num 2))
                                                                                                            (cv$Num 0))))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv_asm_arch_shift
                                                                                                                        cv_aw))))))))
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
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv_add
                                                                                                                        cv_k
                                                                                                                        (cv$Num
                                                                                                                           2))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv_add
                                                                                                                           cv_k
                                                                                                                           (cv$Num
                                                                                                                              2)))))))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 2)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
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
                                                                                                                           (cv_asm_arch_bytes
                                                                                                                              cv_aw))))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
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
                                                                                                                           0))))))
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
                                                                                                                                 (cv_asm_arch_bytes
                                                                                                                                    cv_aw))))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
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
                                                                                                                                       (cv_asm_arch_bytes
                                                                                                                                          cv_aw))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    7)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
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
                                                                                                                                             (cv_asm_arch_bytes
                                                                                                                                                cv_aw))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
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
                                                                                                                                             0))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv_stack_remove_init_memory
                                                                                                                                 cv_aw
                                                                                                                                 cv_k
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Num
                                                                                                                                          0))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                0))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Num
                                                                                                                                                   0))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0))
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0))
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0)
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0))
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0))
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0)
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0))
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0)
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0))
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0)
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0))
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0))
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0))
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      0)
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      0))
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         0)
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         0))
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            0)
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            0))
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0))
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  0)
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  0))
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     0)
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     0))
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        0)
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        0))
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0)
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0))
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              0)
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              0))
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 0)
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 0))
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    0)
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    0))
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
                                                                                                                                                                                                                                          6))
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             1)
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             4))
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                1)
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                1))
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   1)
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   7))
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
                                                                                                                                                                                                                                                         3))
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
                                                                                                                                                                                                                                                            (cv_add
                                                                                                                                                                                                                                                               cv_k
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  2)))
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  0)
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  0))
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     0)
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     0))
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
                                                                                                                                                                                                                                                                        (cv_if
                                                                                                                                                                                                                                                                           cv_gen_gc
                                                                                                                                                                                                                                                                           (cv_add
                                                                                                                                                                                                                                                                              cv_k
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 2))
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              2)))
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              1)
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              2))
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 1)
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 5))
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    1)
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    2))
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       1)
                                                                                                                                                                                                                                                                                    (cv_add
                                                                                                                                                                                                                                                                                       cv_k
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          2)))
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    0))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       18)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             1)
                                                                                                                                          (cv$Num
                                                                                                                                             0))))
                                                                                                                                 (cv$Num
                                                                                                                                    0)))))))))))))))))))))))))))))))))))))))))) -/
def cv_stack_remove_init_code (cv_aw : cv) (cv_gen_gc : cv) (cv_max_heap : cv) (cv_k : cv) : cv :=
  let cv0 :=
    cv_if (cv_lt (cv_mul cv_max_heap (cv_asm_arch_bytes cv_aw)) (cv_exp (cv.Num 2) (cv_asm_arch_width_bits cv_aw)))
      (cv_mul cv_max_heap (cv_asm_arch_bytes cv_aw)) (cv_int_neg (cv.Num 1));
  cv_stackLang_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 4))))))))
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_add (cv.Num 1) (cv_asm_arch_shift cv_aw)))))))))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv_mul (cv.Num 255) (cv_asm_arch_bytes cv_aw)))))
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                                (cv.Pair (cv.Num 7)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                                          (cv.Num 0)))))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_mul (cv.Num 255) (cv_asm_arch_bytes cv_aw)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) cv0)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 5)
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 6)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 5))))))))))
                                              (cv.Num 0))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv_add (cv_asm_arch_shift cv_aw) (cv.Num 1)))))))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 2)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv_add (cv_asm_arch_shift cv_aw) (cv.Num 1)))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 5)
                                                        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 5)
                                                          (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 5)
                                                            (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv_add cv_k (cv.Num 2))
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv.Num 2)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 0) (cv.Num 5))))))))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair cv_k
                                                                  (cv.Pair (cv.Num 4)
                                                                    (cv.Pair (cv.Num 0) (cv.Num 4))))))))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv_add cv_k (cv.Num 1))
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 0) (cv.Num 3))))))))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 1)
                                                              (cv.Pair (cv.Num 3)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 3)
                                                                    (cv.Pair (cv_add cv_k (cv.Num 2)) (cv.Num 0))))))
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv_asm_arch_shift cv_aw))))))))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 1)
                                                                  (cv.Pair (cv.Num 2)
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv_add cv_k (cv.Num 2))
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv_add cv_k (cv.Num 2)))))))))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv_asm_arch_bytes cv_aw))))))))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 1)
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 0) (cv.Num 0))))))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv_asm_arch_bytes cv_aw))))))))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 1)
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 0)
                                                                              (cv.Pair (cv.Num 6)
                                                                                (cv.Pair (cv.Num 0) (cv.Num 0))))))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv_asm_arch_bytes cv_aw))))))))
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 7)
                                                                                    (cv.Pair (cv.Num 0) (cv.Num 0))))))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 1)
                                                                                            (cv_asm_arch_bytes
                                                                                              cv_aw))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 1)
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair (cv.Num 1)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Num 0))))))
                                                                                (cv.Pair
                                                                                  (cv_stack_remove_init_memory cv_aw
                                                                                    cv_k
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 0) (cv.Num 0))
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 0) (cv.Num 0))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Num 0))
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 0))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Num 0))
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Num 0))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Num 0))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv.Num 0))
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num 0))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Num 0))
                                                                                                        (cv.Pair
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Num 0))
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Num
                                                                                                                0))
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Num
                                                                                                                  0))
                                                                                                              (cv.Pair
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    0))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      0)
                                                                                                                    (cv.Num
                                                                                                                      0))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        0)
                                                                                                                      (cv.Num
                                                                                                                        0))
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Num
                                                                                                                          0))
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            0))
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              0)
                                                                                                                            (cv.Num
                                                                                                                              0))
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                0)
                                                                                                                              (cv.Num
                                                                                                                                0))
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  0)
                                                                                                                                (cv.Num
                                                                                                                                  0))
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    0)
                                                                                                                                  (cv.Num
                                                                                                                                    0))
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      0)
                                                                                                                                    (cv.Num
                                                                                                                                      0))
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        0)
                                                                                                                                      (cv.Num
                                                                                                                                        0))
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          0)
                                                                                                                                        (cv.Num
                                                                                                                                          0))
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            0)
                                                                                                                                          (cv.Num
                                                                                                                                            0))
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Num
                                                                                                                                              0)
                                                                                                                                            (cv.Num
                                                                                                                                              0))
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                0)
                                                                                                                                              (cv.Num
                                                                                                                                                0))
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Num
                                                                                                                                                  0)
                                                                                                                                                (cv.Num
                                                                                                                                                  0))
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    0)
                                                                                                                                                  (cv.Num
                                                                                                                                                    0))
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Num
                                                                                                                                                      0)
                                                                                                                                                    (cv.Num
                                                                                                                                                      0))
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Pair
                                                                                                                                                      (cv.Num
                                                                                                                                                        0)
                                                                                                                                                      (cv.Num
                                                                                                                                                        0))
                                                                                                                                                    (cv.Pair
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          1)
                                                                                                                                                        (cv.Num
                                                                                                                                                          6))
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            1)
                                                                                                                                                          (cv.Num
                                                                                                                                                            4))
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              1)
                                                                                                                                                            (cv.Num
                                                                                                                                                              1))
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Pair
                                                                                                                                                              (cv.Num
                                                                                                                                                                1)
                                                                                                                                                              (cv.Num
                                                                                                                                                                7))
                                                                                                                                                            (cv.Pair
                                                                                                                                                              (cv.Pair
                                                                                                                                                                (cv.Num
                                                                                                                                                                  0)
                                                                                                                                                                (cv.Num
                                                                                                                                                                  0))
                                                                                                                                                              (cv.Pair
                                                                                                                                                                (cv.Pair
                                                                                                                                                                  (cv.Num
                                                                                                                                                                    1)
                                                                                                                                                                  (cv.Num
                                                                                                                                                                    3))
                                                                                                                                                                (cv.Pair
                                                                                                                                                                  (cv.Pair
                                                                                                                                                                    (cv.Num
                                                                                                                                                                      0)
                                                                                                                                                                    (cv.Num
                                                                                                                                                                      0))
                                                                                                                                                                  (cv.Pair
                                                                                                                                                                    (cv.Pair
                                                                                                                                                                      (cv.Num
                                                                                                                                                                        1)
                                                                                                                                                                      (cv_add
                                                                                                                                                                        cv_k
                                                                                                                                                                        (cv.Num
                                                                                                                                                                          2)))
                                                                                                                                                                    (cv.Pair
                                                                                                                                                                      (cv.Pair
                                                                                                                                                                        (cv.Num
                                                                                                                                                                          0)
                                                                                                                                                                        (cv.Num
                                                                                                                                                                          0))
                                                                                                                                                                      (cv.Pair
                                                                                                                                                                        (cv.Pair
                                                                                                                                                                          (cv.Num
                                                                                                                                                                            0)
                                                                                                                                                                          (cv.Num
                                                                                                                                                                            0))
                                                                                                                                                                        (cv.Pair
                                                                                                                                                                          (cv.Pair
                                                                                                                                                                            (cv.Num
                                                                                                                                                                              0)
                                                                                                                                                                            (cv.Num
                                                                                                                                                                              0))
                                                                                                                                                                          (cv.Pair
                                                                                                                                                                            (cv.Pair
                                                                                                                                                                              (cv.Num
                                                                                                                                                                                1)
                                                                                                                                                                              (cv_if
                                                                                                                                                                                cv_gen_gc
                                                                                                                                                                                (cv_add
                                                                                                                                                                                  cv_k
                                                                                                                                                                                  (cv.Num
                                                                                                                                                                                    2))
                                                                                                                                                                                (cv.Num
                                                                                                                                                                                  2)))
                                                                                                                                                                            (cv.Pair
                                                                                                                                                                              (cv.Pair
                                                                                                                                                                                (cv.Num
                                                                                                                                                                                  1)
                                                                                                                                                                                (cv.Num
                                                                                                                                                                                  2))
                                                                                                                                                                              (cv.Pair
                                                                                                                                                                                (cv.Pair
                                                                                                                                                                                  (cv.Num
                                                                                                                                                                                    1)
                                                                                                                                                                                  (cv.Num
                                                                                                                                                                                    5))
                                                                                                                                                                                (cv.Pair
                                                                                                                                                                                  (cv.Pair
                                                                                                                                                                                    (cv.Num
                                                                                                                                                                                      1)
                                                                                                                                                                                    (cv.Num
                                                                                                                                                                                      2))
                                                                                                                                                                                  (cv.Pair
                                                                                                                                                                                    (cv.Pair
                                                                                                                                                                                      (cv.Num
                                                                                                                                                                                        1)
                                                                                                                                                                                      (cv_add
                                                                                                                                                                                        cv_k
                                                                                                                                                                                        (cv.Num
                                                                                                                                                                                          2)))
                                                                                                                                                                                    (cv.Num
                                                                                                                                                                                      0))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 18)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv.Num 0))))
                                                                                    (cv.Num
                                                                                      0)))))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_aw cv_gen_gc cv_max_heap cv_k cv_start.
    cv_stack_remove_init_stubs cv_aw cv_gen_gc cv_max_heap cv_k cv_start =
    cv$Pair
      (cv$Pair (cv$Num 0)
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv_stack_remove_init_code cv_aw cv_gen_gc cv_max_heap cv_k)
                  (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 0) cv_start) (cv$Num 0))))))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 95)
                     (cv$Pair (cv$Num 73)
                        (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
               (cv$Pair (cv$Num 1) (cv$Num 0)))))
      (cv$Pair
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_stack_remove_halt_inst (cv$Num 0))
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 95)
                        (cv$Pair (cv$Num 72)
                           (cv$Pair (cv$Num 97)
                              (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 48) (cv$Num 0))))))))
                  (cv$Pair (cv$Num 1) (cv$Num 0)))))
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_stack_remove_halt_inst (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 95)
                           (cv$Pair (cv$Num 72)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 50) (cv$Num 0))))))))
                     (cv$Pair (cv$Num 1) (cv$Num 0))))) (cv$Num 0))) -/
def cv_stack_remove_init_stubs (cv_aw : cv) (cv_gen_gc : cv) (cv_max_heap : cv) (cv_k : cv) (cv_start : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 0)
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_stack_remove_init_code cv_aw cv_gen_gc cv_max_heap cv_k)
            (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 0) cv_start) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 95)
              (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
          (cv.Pair (cv.Num 1) (cv.Num 0)))))
    (cv.Pair
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_stack_remove_halt_inst (cv.Num 0))
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 95)
                (cv.Pair (cv.Num 72)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 48) (cv.Num 0))))))))
            (cv.Pair (cv.Num 1) (cv.Num 0)))))
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_stack_remove_halt_inst (cv.Num 2))
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 95)
                  (cv.Pair (cv.Num 72)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 50) (cv.Num 0))))))))
              (cv.Pair (cv.Num 1) (cv.Num 0)))))
        (cv.Num 0)))

/- HOL4: ∀cv_aw cv_jump cv_off cv_gen_gc cv_max_heap cv_k cv_start cv_prog.
    cv_stack_remove_compile cv_aw cv_jump cv_off cv_gen_gc cv_max_heap cv_k cv_start cv_prog =
    cv_APPEND (cv_stack_remove_init_stubs cv_aw cv_gen_gc cv_max_heap cv_k cv_start)
      (cv_MAP_prog_comp_1 cv_prog cv_k cv_off cv_jump cv_aw) -/
def cv_stack_remove_compile (cv_aw : cv) (cv_jump : cv) (cv_off : cv) (cv_gen_gc : cv) (cv_max_heap : cv) (cv_k : cv) (cv_start : cv) (cv_prog : cv) : cv :=
  cv_APPEND (cv_stack_remove_init_stubs cv_aw cv_gen_gc cv_max_heap cv_k cv_start)
    (cv_MAP_prog_comp_1 cv_prog cv_k cv_off cv_jump cv_aw)

/- HOL4: ∀cv_aw cv_stack_conf cv_data_conf cv_max_heap cv_sp cv_offset cv_prog.
    cv_stack_to_lab_compile cv_aw cv_stack_conf cv_data_conf cv_max_heap cv_sp cv_offset cv_prog =
    (let
       cv0 = cv_stack_rawcall_compile cv_prog;
       cv1 = cv_stack_alloc_compile cv_aw cv_data_conf cv0;
       cv2 =
         cv_stack_remove_compile cv_aw (cv_stack_to_lab_recordtype.config.seldef.jump cv_stack_conf) cv_offset
           (cv_stack_to_lab_is_gen_gc (cv_data_to_word_recordtype.config.seldef.gc_kind cv_data_conf)) cv_max_heap cv_sp
           (cv$Num 69) cv1;
       cv3 = cv_stack_names_compile (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_stack_conf) cv2
     in
       cv_MAP_prog_to_section cv3) -/
def cv_stack_to_lab_compile (cv_aw : cv) (cv_stack_conf : cv) (cv_data_conf : cv) (cv_max_heap : cv) (cv_sp : cv) (cv_offset : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_stack_rawcall_compile cv_prog;
  let cv1 := cv_stack_alloc_compile cv_aw cv_data_conf cv0;
  let cv2 :=
    cv_stack_remove_compile cv_aw (backend_cv.cv_stack_to_lab_recordtype.config.seldef.jump cv_stack_conf) cv_offset
      (cv_stack_to_lab_is_gen_gc (backend_cv.cv_data_to_word_recordtype.config.seldef.gc_kind cv_data_conf)) cv_max_heap
      cv_sp (cv.Num 69) cv1;
  let cv3 := cv_stack_names_compile (backend_cv.cv_stack_to_lab_recordtype.config.seldef.reg_names cv_stack_conf) cv2;
  cv_MAP_prog_to_section cv3

/- HOL4: ∀cv_aw cv_conf.
    cv_stack_alloc_stubs cv_aw cv_conf =
    cv$Pair
      (cv$Pair (cv$Num 4)
         (cv$Pair
            (cv$Pair (cv$Num 6) (cv$Pair (cv_stack_alloc_word_gc_code cv_aw cv_conf) (cv$Pair (cv$Num 13) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))
               (cv$Pair (cv$Num 1) (cv$Num 0))))) (cv$Num 0) -/
def cv_stack_alloc_stubs (cv_aw : cv) (cv_conf : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 4)
      (cv.Pair
        (cv.Pair (cv.Num 6) (cv.Pair (cv_stack_alloc_word_gc_code cv_aw cv_conf) (cv.Pair (cv.Num 13) (cv.Num 0))))
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0)))))
          (cv.Pair (cv.Num 1) (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stack_alloc_stub_names cv_v =
    cv$Pair
      (cv$Pair (cv$Num 4)
         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))) (cv$Num 0) -/
def cv_stack_alloc_stub_names (cv_v : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 4)
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0))))))
    (cv.Num 0)

/- HOL4: ∀x_l. PARTITION_is_const x_l = PARTITION is_const x_l -/
def PARTITION_is_const (x_l : List exp) : List exp × List exp := PARTITION is_const x_l

/- HOL4: ∀x_l2 x_l1 x_v. PART_is_const_NIL_NIL x_l2 x_l1 x_v = PART is_const x_v x_l1 x_l2 -/
def PART_is_const_NIL_NIL (x_l2 : List exp) (x_l1 : List exp) (x_v : List exp) : List exp × List exp :=
  PART is_const x_v x_l1 x_l2

/- HOL4: ∀cv_n.
    cv_multiword_n2mw cv_n =
    cv_if (cv_sub cv_n (cv$Num 0))
      (cv$Pair (cv_mod cv_n (cv$Num 4294967296)) (cv_multiword_n2mw (cv_div cv_n (cv$Num 4294967296)))) (cv$Num 0) -/
def cv_multiword_n2mw : cv → cv
  | cv_n =>
    if h : c2b (cv_sub cv_n (cv.Num 0)) then
      cv.Pair (cv_mod cv_n (cv.Num 4294967296)) (cv_multiword_n2mw (cv_div cv_n (cv.Num 4294967296)))
    else cv.Num 0
  termination_by n => c2n n
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_n.
    cv_multiword_n2mw' cv_n =
    cv_if (cv_sub cv_n (cv$Num 0))
      (cv$Pair (cv_mod cv_n (cv$Num 18446744073709551616))
         (cv_multiword_n2mw' (cv_div cv_n (cv$Num 18446744073709551616)))) (cv$Num 0) -/
def cv_multiword_n2mw' : cv → cv
  | cv_n =>
    if h : c2b (cv_sub cv_n (cv.Num 0)) then
      cv.Pair (cv_mod cv_n (cv.Num 18446744073709551616)) (cv_multiword_n2mw' (cv_div cv_n (cv.Num 18446744073709551616)))
    else cv.Num 0
  termination_by n => c2n n
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_i. cv_multiword_i2mw cv_i = cv$Pair (cv_int_lt cv_i (cv$Num 0)) (cv_multiword_n2mw (cv_abs cv_i)) -/
def cv_multiword_i2mw (cv_i : cv) : cv :=
  cv.Pair (cv_int_lt cv_i (cv.Num 0)) (cv_multiword_n2mw (cv_abs cv_i))

/- HOL4: ∀cv_i. cv_multiword_i2mw' cv_i = cv$Pair (cv_int_lt cv_i (cv$Num 0)) (cv_multiword_n2mw' (cv_abs cv_i)) -/
def cv_multiword_i2mw' (cv_i : cv) : cv :=
  cv.Pair (cv_int_lt cv_i (cv.Num 0)) (cv_multiword_n2mw' (cv_abs cv_i))

/- HOL4: ∀x_pt y_v1. mapi_lam_lam_get_spillcost___l x_pt y_v1 = mapi (λv4 v5. get_spillcost v5 (lookup v4 y_v1 = NONE)) x_pt -/
def mapi_lam_lam_get_spillcost___l (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) (y_v1 : spt Unit) : spt Nat :=
  mapi (fun v4 v5 => get_spillcost v5 (lookup v4 y_v1 = none)) x_pt

/- HOL4: ∀x_v x_i y_y_v1.
    mapi0_lam_lam_get_spillcost___ x_v x_i y_y_v1 = mapi0 (λv0 v1. get_spillcost v1 (lookup v0 y_y_v1 = NONE)) x_i x_v -/
def mapi0_lam_lam_get_spillcost___ (x_v : spt (Nat × Nat × Nat × Nat × Nat)) (x_i : Nat) (y_y_v1 : spt Unit) : spt Nat :=
  mapi0 (fun v0 v1 => get_spillcost v1 (lookup v0 y_y_v1 = none)) x_i x_v

/- HOL4: ∀x_v. MAP_w2i x_v = MAP w2i x_v -/
def MAP_w2i (x_v : List (word (Fin 32))) : List Int := MAP w2i x_v

/- HOL4: ∀x_v. MAP_w2i_1 x_v = MAP w2i x_v -/
def MAP_w2i_1 (x_v : List (word (Fin 64))) : List Int := MAP w2i x_v

/- HOL4: ∀x_v. MAP_rm_const x_v = MAP rm_const x_v -/
def MAP_rm_const (x_v : List exp) : List Int := MAP rm_const x_v

/- HOL4: ∀x_v. MAP_prog_to_section x_v = MAP prog_to_section x_v -/
def MAP_prog_to_section (x_v : List (Nat × stackLang.prog × metadata)) : List sec := MAP prog_to_section x_v

/- HOL4: ∀x_v y_f. MAP_prog_comp x_v y_f = MAP (prog_comp y_f) x_v -/
def MAP_prog_comp (x_v : List (Nat × stackLang.prog × metadata)) (y_f : spt Nat) : List (Nat × stackLang.prog × metadata) :=
  MAP (stack_names.prog_comp y_f) x_v

/- HOL4: ∀x_v. MAP_prog_comp_2 x_v = MAP prog_comp x_v -/
def MAP_prog_comp_2 (x_v : List (Nat × stackLang.prog × metadata)) : List (Nat × stackLang.prog × metadata) :=
  MAP stack_alloc.prog_comp x_v

/- HOL4: ∀x_v y_k y_off y_jump y_aw. MAP_prog_comp_1 x_v y_k y_off y_jump y_aw = MAP (prog_comp y_aw y_jump y_off y_k) x_v -/
def MAP_prog_comp_1 (x_v : List (Nat × stackLang.prog × metadata)) (y_k : Nat) (y_off : Int × Int) (y_jump : Prop) (y_aw : arch_width) : List (Nat × stackLang.prog × metadata) :=
  MAP (stack_remove.prog_comp y_aw y_jump y_off y_k) x_v

/- HOL4: ∀x_v y_v0. map_pair_format_var_format_var x_v y_v0 = map_pair (format_var y_v0) (format_var y_v0) x_v -/
def map_pair_format_var_format_var (x_v : List (Option Nat × Option Nat)) (y_v0 : Nat) : List ((Nat ⊕ Nat) × (Nat ⊕ Nat)) :=
  map_pair (format_var y_v0) (format_var y_v0) x_v

/- HOL4: ∀x_v. map_pair_DIV2_DIV2 x_v = map_pair DIV2 DIV2 x_v -/
def map_pair_DIV2_DIV2 (x_v : List (Nat × Nat)) : List (Nat × Nat) := map_pair DIV2 DIV2 x_v

/- HOL4: ∀x_v y_ssa. MAP_option_lookup x_v y_ssa = MAP (option_lookup y_ssa) x_v -/
def MAP_option_lookup (x_v : List Nat) (y_ssa : spt Nat) : List Nat := MAP (option_lookup y_ssa) x_v

/- HOL4: ∀x_v y_colour. MAP_o_total_colour_SND x_v y_colour = MAP (total_colour y_colour ∘ SND) x_v -/
def MAP_o_total_colour_SND (x_v : List (Nat × Nat)) (y_colour : spt Nat) : List Nat :=
  MAP (total_colour y_colour ∘ Prod.snd) x_v

/- HOL4: ∀x_v. MAP_o_n2w_ORD_explode x_v = MAP (n2w ∘ ORD) x_v -/
def MAP_o_n2w_ORD_explode (x_v : List char) : List (word (Fin 8)) := MAP (n2w ∘ ORD) x_v

/- HOL4: ∀x_v y_m. MAP_lookup_mem x_v y_m = MAP (lookup_mem y_m) x_v -/
def MAP_lookup_mem (x_v : List Nat) (y_m : spt (Prop × Int)) : List (Prop × Int) := MAP (lookup_mem y_m) x_v

/- HOL4: ∀x_v y_v. MAP_lam_pair_CASE_lam_lam_pair x_v y_v = MAP (λv1. case v1 of (v2,v4,v5) => (v2,comp_top y_v v4,v5)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair {α : Type} (x_v : List (Nat × stackLang.prog × α)) (y_v : spt Nat) : List (Nat × stackLang.prog × α) :=
  MAP
    (fun v1 =>
      match v1 with
      | (v2, v3) =>
        match v3 with
        | (v4, v5) => (v2, comp_top y_v v4, v5))
    x_v

/- HOL4: ∀x_v y_bits.
    MAP_lam_pair_CASE_lam_lam_Num_ x_v y_bits = MAP (λv0. case v0 of (v1,v2) => Num (v2 % &(2 ** y_bits))) x_v -/
def MAP_lam_pair_CASE_lam_lam_Num_ (x_v : List (Prop × Int)) (y_bits : Nat) : List Nat :=
  MAP
    (fun v0 =>
      match v0 with
      | (_, v2) => Num (int_mod v2 (int_of_num (2 ^ y_bits))))
    x_v

/- HOL4: ∀x_v y_y_v0.
    MAP_lam_pair_CASE_lam_lam___op x_v y_y_v0 = MAP (λv0. case v0 of (v1,v2) => (option_lookup y_y_v0 v1,v2)) x_v -/
def MAP_lam_pair_CASE_lam_lam___op (x_v : List (Nat × Unit)) (y_y_v0 : spt Nat) : List (Nat × Unit) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) => (option_lookup y_y_v0 v1, v2))
    x_v

/- HOL4: ∀x_v y_k y_f.
    MAP_lam_pair_CASE_lam_lam_____ x_v y_k y_f = MAP (λv0. case v0 of (v1,v2) => y_f − 1 − (v1 DIV 2 − y_k)) x_v -/
def MAP_lam_pair_CASE_lam_lam_____ (x_v : List (Nat × Unit)) (y_k : Nat) (y_f : Nat) : List Nat :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, _) => y_f - 1 - (v1 / 2 - y_k))
    x_v

/- HOL4: ∀x_v y_v0. MAP_lam_pair_CASE_lam_lam____ x_v y_v0 = MAP (λv2. case v2 of (v3,v4) => (y_v0,v3,v4)) x_v -/
def MAP_lam_pair_CASE_lam_lam____ (x_v : List (Nat × Nat)) (y_v0 : Nat) : List (Nat × Nat × Nat) :=
  MAP
    (fun v2 =>
      match v2 with
      | (v3, v4) => (y_v0, v3, v4))
    x_v

/- HOL4: ∀x_v. map_lam_one x_v = map (λv0. ()) x_v -/
def map_lam_one {α : Type} (x_v : spt α) : spt Unit := map (fun v0 => ()) x_v

/- HOL4: ∀x_v y_cur_ssa y_tgt_ssa.
    MAP_lam_LET_lam_option_CASE_NI x_v y_cur_ssa y_tgt_ssa =
    MAP (λv1. (let v2 = lookup v1 y_cur_ssa in case v2 of NONE => [] | SOME v3 => [(option_lookup y_tgt_ssa v1,v3)]))
      x_v -/
def MAP_lam_LET_lam_option_CASE_NI (x_v : List Nat) (y_cur_ssa : spt Nat) (y_tgt_ssa : spt Nat) : List (List (Nat × Nat)) :=
  MAP
    (fun v1 =>
      let v2 := lookup v1 y_cur_ssa;
      match v2 with
      | none => []
      | some v3 => [(option_lookup y_tgt_ssa v1, v3)])
    x_v

/- HOL4: ∀x_v. MAP_lam_fake_move x_v = MAP (λv8. fake_move v8) x_v -/
def MAP_lam_fake_move (x_v : List Nat) : List wordLang.prog := MAP (fun v8 => fake_move v8) x_v

/- HOL4: ∀x_v. MAP_lam___F x_v = MAP (λv6. (F,v6)) x_v -/
def MAP_lam___F (x_v : List Int) : List (Prop × Int) := MAP (fun v6 => (False, v6)) x_v

/- HOL4: ∀x_v y_v'. MAP_get_coalescecost x_v y_v' = MAP (get_coalescecost y_v') x_v -/
def MAP_get_coalescecost (x_v : List (Nat × Nat × Nat × Nat)) (y_v' : spt Nat) : List (Nat × Nat × Nat) :=
  MAP (get_coalescecost y_v') x_v

/- HOL4: ∀x_v. MAP_Const x_v = MAP Const x_v -/
def MAP_Const (x_v : List Int) : List exp := MAP wordLang.Const x_v

/- HOL4: ∀x_v. MAP___bits_of_num_Num_int_not x_v = MAP $¬ x_v -/
def MAP___bits_of_num_Num_int_not (x_v : List Prop) : List Prop := MAP (fun x => ¬x) x_v

/- HOL4: ∀cv_i.
    cv_integer_word_i2w cv_i =
    cv_if (cv_int_lt cv_i (cv$Num 0))
      (cv_word_sub (cv$Num 0) (cv_mod (cv_abs (cv_int_neg cv_i)) (cv$Num 4294967296)) (cv$Num 4294967296))
      (cv_mod (cv_abs cv_i) (cv$Num 4294967296)) -/
def cv_integer_word_i2w (cv_i : cv) : cv :=
  cv_if (cv_int_lt cv_i (cv.Num 0))
    (cv_word_sub (cv.Num 0) (cv_mod (cv_abs (cv_int_neg cv_i)) (cv.Num 4294967296)) (cv.Num 4294967296))
    (cv_mod (cv_abs cv_i) (cv.Num 4294967296))

/- HOL4: ∀cv_i.
    cv_integer_word_i2w' cv_i =
    cv_if (cv_int_lt cv_i (cv$Num 0))
      (cv_word_sub (cv$Num 0) (cv_mod (cv_abs (cv_int_neg cv_i)) (cv$Num 18446744073709551616))
         (cv$Num 18446744073709551616)) (cv_mod (cv_abs cv_i) (cv$Num 18446744073709551616)) -/
def cv_integer_word_i2w' (cv_i : cv) : cv :=
  cv_if (cv_int_lt cv_i (cv.Num 0))
    (cv_word_sub (cv.Num 0) (cv_mod (cv_abs (cv_int_neg cv_i)) (cv.Num 18446744073709551616))
      (cv.Num 18446744073709551616))
    (cv_mod (cv_abs cv_i) (cv.Num 18446744073709551616))

/- HOL4: ∀x_v y_v x_i. genlist_0_lam_IN_LIST_TO_SET x_v y_v x_i = genlist x_i (λv1. MEM v1 y_v) x_v -/
def genlist_0_lam_IN_LIST_TO_SET (x_v : Nat) (y_v : List Nat) (x_i : Nat) : List Prop :=
  genlist x_i (fun v1 => IN v1 (LIST_TO_SET y_v)) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam___2___1_LENGTH x_v x_i = genlist x_i (λv22. 2 * (v22 + 1)) x_v -/
def genlist_0_lam___2___1_LENGTH (x_v : Nat) (x_i : Nat) : List Nat :=
  genlist x_i (fun v22 => 2 * (v22 + 1)) x_v

/- HOL4: ∀x_v x_e. FOLDR_Seq_Skip_MAP_lam_fake_mo x_v x_e = FOLDR Seq x_e x_v -/
def FOLDR_Seq_Skip_MAP_lam_fake_mo (x_v : List wordLang.prog) (x_e : wordLang.prog) : wordLang.prog :=
  FOLDR wordLang.Seq x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_int_xor_int_of_num_0 x_v x_e = FOLDR int_xor x_e x_v -/
def FOLDR_int_xor_int_of_num_0 (x_v : List Int) (x_e : Int) : Int := FOLDR int_xor x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_int_or_int_of_num_0 x_v x_e = FOLDR int_or x_e x_v -/
def FOLDR_int_or_int_of_num_0 (x_v : List Int) (x_e : Int) : Int := FOLDR int_or x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_int_and_int_neg_int_of_n x_v x_e = FOLDR int_and x_e x_v -/
def FOLDR_int_and_int_neg_int_of_n (x_v : List Int) (x_e : Int) : Int := FOLDR int_and x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_int_add_int_of_num_0 x_v x_e = FOLDR $+ x_e x_v -/
def FOLDR_int_add_int_of_num_0 (x_v : List Int) (x_e : Int) : Int := FOLDR HAdd.hAdd x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_delete_MAP_FST x_v x_e = FOLDR delete x_e x_v -/
def FOLDR_delete_MAP_FST (x_v : List Nat) (x_e : spt Unit) : spt Unit := FOLDR delete x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_delete_filter_v_is_gc_co x_v x_e = FOLDR delete x_e x_v -/
def FOLDR_delete_filter_v_is_gc_co (x_v : List Nat) (x_e : spt Int) : spt Int := FOLDR delete x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_add1_rhs_reg_MAP_SND x_v x_e = FOLDR add1_rhs_reg x_e x_v -/
def FOLDR_add1_rhs_reg_MAP_SND (x_v : List Nat) (x_e : spt (Nat × Nat × Nat × Nat × Nat)) : spt (Nat × Nat × Nat × Nat × Nat) :=
  FOLDR add1_rhs_reg x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_add1_lhs_reg_FOLDR_add1_ x_v x_e = FOLDR add1_lhs_reg x_e x_v -/
def FOLDR_add1_lhs_reg_FOLDR_add1_ (x_v : List Nat) (x_e : spt (Nat × Nat × Nat × Nat × Nat)) : spt (Nat × Nat × Nat × Nat × Nat) :=
  FOLDR add1_lhs_reg x_e x_v

/- HOL4: ∀x_v. filter_v_is_gc_const x_v = filter_v is_gc_const x_v -/
def filter_v_is_gc_const (x_v : spt Int) : spt Int := filter_v is_gc_const x_v

/- HOL4: ∀x_v. FILTER_lam_pair_CASE_lam_lam___2 x_v = FILTER (λv1. case v1 of (v2,v3) => v2 ≠ v3) x_v -/
def FILTER_lam_pair_CASE_lam_lam___2 (x_v : List (Nat × Nat)) : List (Nat × Nat) :=
  FILTER
    (fun v1 =>
      match v1 with
      | (v2, v3) => ¬v2 = v3)
    x_v

/- HOL4: ∀x_v y_v. FILTER_lam_pair_CASE_lam_lam___1 x_v y_v = FILTER (λv10. case v10 of (v11,v12) => ¬MEM v11 y_v) x_v -/
def FILTER_lam_pair_CASE_lam_lam___1 (x_v : List (Nat × Nat)) (y_v : List Nat) : List (Nat × Nat) :=
  FILTER
    (fun v10 =>
      match v10 with
      | (v11, _) => ¬IN v11 (LIST_TO_SET y_v))
    x_v

/- HOL4: ∀x_v y_live.
    FILTER_lam_pair_CASE_lam_lam__ x_v y_live = FILTER (λv2. case v2 of (v3,v4) => lookup v3 y_live = SOME ()) x_v -/
def FILTER_lam_pair_CASE_lam_lam__ (x_v : List (Nat × Nat)) (y_live : spt Unit) : List (Nat × Nat) :=
  FILTER
    (fun v2 =>
      match v2 with
      | (v3, _) => lookup v3 y_live = some ())
    x_v

/- HOL4: ∀x_v y_v1''. FILTER_lam_IN_LIST_TO_SET x_v y_v1'' = FILTER (λv17. MEM v17 y_v1'') x_v -/
def FILTER_lam_IN_LIST_TO_SET (x_v : List store_name) (y_v1'' : List store_name) : List store_name :=
  FILTER (fun v17 => IN v17 (LIST_TO_SET y_v1'')) x_v

/- HOL4: ∀x_v y_ssa. FILTER_lam___lookup_NONE x_v y_ssa = FILTER (λv1. lookup v1 y_ssa = NONE) x_v -/
def FILTER_lam___lookup_NONE (x_v : List Nat) (y_ssa : spt Nat) : List Nat :=
  FILTER (fun v1 => lookup v1 y_ssa = none) x_v

/- HOL4: ∀x_v y_v1. FILTER_lam____ x_v y_v1 = FILTER (λv2. y_v1 ≠ v2) x_v -/
def FILTER_lam____ (x_v : List store_name) (y_v1 : store_name) : List store_name :=
  FILTER (fun v2 => ¬y_v1 = v2) x_v

/- HOL4: ∀x_v y_v0.
    EVERY_lam_pair_CASE_lam_lam___ x_v y_v0 ⇔
    EVERY (λv2. case v2 of (v3,v4) => total_colour y_v0 v3 ≠ total_colour y_v0 v4) x_v -/
def EVERY_lam_pair_CASE_lam_lam___ (x_v : List (Nat × Nat)) (y_v0 : spt Nat) : Prop :=
  EVERY
    (fun v2 =>
      match v2 with
      | (v3, v4) => ¬total_colour y_v0 v3 = total_colour y_v0 v4)
    x_v

/- HOL4: ∀cv_c.
    cv_data_to_word_XorLoop_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                              (cv$Pair
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 2)))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Num 7)))
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                               (cv$Pair (cv$Num 15)
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))))))))))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 2)))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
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
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_asm_arch_bytes
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 9))
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 7))
                                                                              (cv$Num 0)))))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Num 5)))
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 6)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 2))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv_asm_arch_bytes
                                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                   cv_c))) (cv$Num 0)))))
                                                                              (cv$Num 9)))
                                                                        (cv$Pair (cv$Num 9)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 4))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv_mul (cv$Num 2)
                                                                                                      (cv_asm_arch_bytes
                                                                                                         (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                            cv_c))))
                                                                                                (cv$Num 0)))))))
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Num 2))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv_mul
                                                                                                            (cv$Num 2)
                                                                                                            (cv_asm_arch_bytes
                                                                                                               (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                  cv_c))))
                                                                                                      (cv$Num 0)))))))
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 36))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 6)
                                                                                                            (cv$Num 0)))))
                                                                                                (cv$Num 0))))))))))))))))))))))))))))))) -/
def cv_data_to_word_XorLoop_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                    (cv.Pair
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                          (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 2)))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Num 7)))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                          (cv.Pair (cv.Num 15)
                                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))))))))))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 2)))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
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
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_asm_arch_bytes
                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                          (cv.Num 0))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 6)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 5)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 9))
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7)) (cv.Num 0)))))))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Num 5)))
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 6)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 0)
                                                              (cv_asm_arch_bytes
                                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                  cv_c)))
                                                            (cv.Num 0)))))
                                                    (cv.Num 9)))
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 4)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv_mul (cv.Num 2)
                                                                    (cv_asm_arch_bytes
                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))))
                                                                (cv.Num 0)))))))
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 4)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv_mul (cv.Num 2)
                                                                        (cv_asm_arch_bytes
                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                            cv_c))))
                                                                    (cv.Num 0)))))))
                                                        (cv.Pair (cv.Num 8)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 36))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Num 2)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 6) (cv.Num 0)))))
                                                                (cv.Num 0)))))))))))))))))))))))))))))))

/- HOL4: ∀cv_v.
    cv_data_to_word_list_Seq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv_fst cv_v) (cv_data_to_word_list_Seq (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv_fst cv_v)) (cv$Num 0) -/
def cv_data_to_word_list_Seq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv_fst cv_v) (cv_data_to_word_list_Seq (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv_fst cv_v))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_header cv_dest cv_i.
    cv_data_to_word_WriteWord64 cv_c cv_header cv_dest cv_i =
    cv_data_to_word_list_Seq
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv$Num 0))))) cv_i))
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) cv_header)))
               (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 3)))
                  (cv$Pair
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv_mul (cv$Num 2)
                                             (cv_asm_arch_bytes
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))) (cv$Num 0)))))))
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
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv_sub (cv_data_to_word_shift_length cv_c)
                                                      (cv_asm_arch_shift
                                                         (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))) (cv$Num 0))))))) -/
def cv_data_to_word_WriteWord64 (cv_c : cv) (cv_header : cv) (cv_dest : cv) (cv_i : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv.Num 0)))))
            cv_i))
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) cv_header)))
          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 3)))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_mul (cv.Num 2)
                              (cv_asm_arch_bytes
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                          (cv.Num 0)))))))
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
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                (cv.Num 0)))))))

/- HOL4: ∀cv_c cv_header cv_dest cv_i1 cv_i2.
    cv_data_to_word_WriteWord64_on_32 cv_c cv_header cv_dest cv_i1 cv_i2 =
    cv_data_to_word_list_Seq
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv$Num 0))))) cv_i2))
            (cv$Pair
               (cv$Pair (cv$Num 6)
                  (cv$Pair
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv_mul (cv$Num 2)
                                       (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                 (cv$Num 0))))) cv_i1))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) cv_header)))
                  (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 3)))
                     (cv$Pair
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv_mul (cv$Num 3)
                                                (cv_asm_arch_bytes
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                          (cv$Num 0)))))))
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
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))
                                                   (cv$Pair (cv$Num 0)
                                                      (cv_sub (cv_data_to_word_shift_length cv_c)
                                                         (cv_asm_arch_shift
                                                            (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))) (cv$Num 0)))))))) -/
def cv_data_to_word_WriteWord64_on_32 (cv_c : cv) (cv_header : cv) (cv_dest : cv) (cv_i1 : cv) (cv_i2 : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv.Num 0)))))
            cv_i2))
        (cv.Pair
          (cv.Pair (cv.Num 6)
            (cv.Pair
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_mul (cv.Num 2)
                          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                      (cv.Num 0)))))
              cv_i1))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) cv_header)))
            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 3)))
              (cv.Pair
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_mul (cv.Num 3)
                                (cv_asm_arch_bytes
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                            (cv.Num 0)))))))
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
                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                  (cv.Num 0))))))))

/- HOL4: ∀cv_c cv_header cv_dest cv_i1.
    cv_data_to_word_WriteWord32_on_32 cv_c cv_header cv_dest cv_i1 =
    cv_data_to_word_list_Seq
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv$Num 0))))) cv_i1))
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) cv_header)))
               (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 3)))
                  (cv$Pair
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv_mul (cv$Num 2)
                                             (cv_asm_arch_bytes
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))) (cv$Num 0)))))))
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
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv_sub (cv_data_to_word_shift_length cv_c)
                                                      (cv_asm_arch_shift
                                                         (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))) (cv$Num 0))))))) -/
def cv_data_to_word_WriteWord32_on_32 (cv_c : cv) (cv_header : cv) (cv_dest : cv) (cv_i1 : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv.Num 0)))))
            cv_i1))
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) cv_header)))
          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 3)))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv_mul (cv.Num 2)
                              (cv_asm_arch_bytes
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                          (cv.Num 0)))))))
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
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                (cv.Num 0)))))))

/- HOL4: ∀cv_offset cv_a cv_b cv_n cv_p.
    cv_data_to_word_WriteLastByte_aux cv_offset cv_a cv_b cv_n cv_p =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair cv_n
            (cv$Pair (cv$Pair (cv$Num 1) cv_offset)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Pair cv_b (cv$Pair cv_a cv_offset))))) cv_p)))))) -/
def cv_data_to_word_WriteLastByte_aux (cv_offset : cv) (cv_a : cv) (cv_b : cv) (cv_n : cv) (cv_p : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair cv_n
        (cv.Pair (cv.Pair (cv.Num 1) cv_offset)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair cv_b (cv.Pair cv_a cv_offset)))))
                cv_p))))))

/- HOL4: ∀cv_c cv_a cv_b cv_n.
    cv_data_to_word_WriteLastBytes cv_c cv_a cv_b cv_n =
    cv_data_to_word_WriteLastByte_aux (cv$Num 0) cv_a cv_b cv_n
      (cv_data_to_word_WriteLastByte_aux (cv$Num 1) cv_a cv_b cv_n
         (cv_data_to_word_WriteLastByte_aux (cv$Num 2) cv_a cv_b cv_n
            (cv_data_to_word_WriteLastByte_aux (cv$Num 3) cv_a cv_b cv_n
               (cv_if
                  (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 32))
                  (cv$Num 0)
                  (cv_data_to_word_WriteLastByte_aux (cv$Num 4) cv_a cv_b cv_n
                     (cv_data_to_word_WriteLastByte_aux (cv$Num 5) cv_a cv_b cv_n
                        (cv_data_to_word_WriteLastByte_aux (cv$Num 6) cv_a cv_b cv_n
                           (cv_data_to_word_WriteLastByte_aux (cv$Num 7) cv_a cv_b cv_n (cv$Num 0))))))))) -/
def cv_data_to_word_WriteLastBytes (cv_c : cv) (cv_a : cv) (cv_b : cv) (cv_n : cv) : cv :=
  cv_data_to_word_WriteLastByte_aux (cv.Num 0) cv_a cv_b cv_n
    (cv_data_to_word_WriteLastByte_aux (cv.Num 1) cv_a cv_b cv_n
      (cv_data_to_word_WriteLastByte_aux (cv.Num 2) cv_a cv_b cv_n
        (cv_data_to_word_WriteLastByte_aux (cv.Num 3) cv_a cv_b cv_n
          (cv_if
            (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
              (cv.Num 32))
            (cv.Num 0)
            (cv_data_to_word_WriteLastByte_aux (cv.Num 4) cv_a cv_b cv_n
              (cv_data_to_word_WriteLastByte_aux (cv.Num 5) cv_a cv_b cv_n
                (cv_data_to_word_WriteLastByte_aux (cv.Num 6) cv_a cv_b cv_n
                  (cv_data_to_word_WriteLastByte_aux (cv.Num 7) cv_a cv_b cv_n (cv.Num 0)))))))))

/- HOL4: ∀cv_a cv_is_bigendian.
    cv_byte_byte_index cv_a cv_is_bigendian =
    (let
       cv0 = cv$Num 4
     in
       cv_if cv_is_bigendian (cv_mul (cv$Num 8) (cv_sub (cv_sub cv0 (cv$Num 1)) (cv_mod cv_a cv0)))
         (cv_mul (cv$Num 8) (cv_mod cv_a cv0))) -/
def cv_byte_byte_index (cv_a : cv) (cv_is_bigendian : cv) : cv :=
  let cv0 := cv.Num 4;
  cv_if cv_is_bigendian (cv_mul (cv.Num 8) (cv_sub (cv_sub cv0 (cv.Num 1)) (cv_mod cv_a cv0)))
    (cv_mul (cv.Num 8) (cv_mod cv_a cv0))

/- HOL4: ∀cv_a cv_b cv_w cv_be.
    cv_byte_set_byte cv_a cv_b cv_w cv_be =
    (let
       cv0 = cv_byte_byte_index cv_a cv_be
     in
       cv_if (cv_sub cv0 (cv$Num 0))
         (cv_if (cv_eq cv0 (cv$Num 8))
            (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 8))) (cv$Num 4294967296))
               (cv_word_and cv_w (cv$Num 4294902015)))
            (cv_if (cv_eq cv0 (cv$Num 16))
               (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 16))) (cv$Num 4294967296))
                  (cv_word_and cv_w (cv$Num 4278255615)))
               (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 24))) (cv$Num 4294967296))
                  (cv_word_and cv_w (cv$Num 16777215))))) (cv_word_or cv_b (cv_word_and cv_w (cv$Num 4294967040)))) -/
def cv_byte_set_byte (cv_a : cv) (cv_b : cv) (cv_w : cv) (cv_be : cv) : cv :=
  let cv0 := cv_byte_byte_index cv_a cv_be;
  cv_if (cv_sub cv0 (cv.Num 0))
    (cv_if (cv_eq cv0 (cv.Num 8))
      (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 8))) (cv.Num 4294967296))
        (cv_word_and cv_w (cv.Num 4294902015)))
      (cv_if (cv_eq cv0 (cv.Num 16))
        (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 16))) (cv.Num 4294967296))
          (cv_word_and cv_w (cv.Num 4278255615)))
        (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 24))) (cv.Num 4294967296))
          (cv_word_and cv_w (cv.Num 16777215)))))
    (cv_word_or cv_b (cv_word_and cv_w (cv.Num 4294967040)))

/- HOL4: ∀cv_w cv_k cv_bs cv_be cv_a.
    cv_byte_bytes_to_word cv_k cv_a cv_bs cv_w cv_be =
    cv_if (cv_sub cv_k (cv$Num 0))
      (cv_if (cv_ispair cv_bs)
         (cv_byte_set_byte cv_a (cv_fst cv_bs)
            (cv_byte_bytes_to_word (cv_sub cv_k (cv$Num 1)) (cv_mod (cv_add cv_a (cv$Num 1)) (cv$Num 4294967296))
               (cv_snd cv_bs) cv_w cv_be) cv_be) cv_w) cv_w -/
def cv_byte_bytes_to_word (cv_k : cv) (cv_a : cv) (cv_bs : cv) (cv_w : cv) (cv_be : cv) : cv :=
  cv_if (cv_sub cv_k (cv.Num 0))
    (cv_if (cv_ispair cv_bs)
      (cv_byte_set_byte cv_a (cv_fst cv_bs)
        (cv_byte_bytes_to_word (cv_sub cv_k (cv.Num 1)) (cv_mod (cv_add cv_a (cv.Num 1)) (cv.Num 4294967296))
          (cv_snd cv_bs) cv_w cv_be)
        cv_be)
      cv_w)
    cv_w

/- HOL4: ∀cv_a cv_is_bigendian.
    cv_byte_byte_index' cv_a cv_is_bigendian =
    (let
       cv0 = cv$Num 8
     in
       cv_if cv_is_bigendian (cv_mul (cv$Num 8) (cv_sub (cv_sub cv0 (cv$Num 1)) (cv_mod cv_a cv0)))
         (cv_mul (cv$Num 8) (cv_mod cv_a cv0))) -/
def cv_byte_byte_index' (cv_a : cv) (cv_is_bigendian : cv) : cv :=
  let cv0 := cv.Num 8;
  cv_if cv_is_bigendian (cv_mul (cv.Num 8) (cv_sub (cv_sub cv0 (cv.Num 1)) (cv_mod cv_a cv0)))
    (cv_mul (cv.Num 8) (cv_mod cv_a cv0))

/- HOL4: ∀cv_a cv_b cv_w cv_be.
    cv_byte_set_byte' cv_a cv_b cv_w cv_be =
    (let
       cv0 = cv_byte_byte_index' cv_a cv_be
     in
       cv_if (cv_sub cv0 (cv$Num 0))
         (cv_if (cv_eq cv0 (cv$Num 8))
            (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 8))) (cv$Num 18446744073709551616))
               (cv_word_and cv_w (cv$Num 18446744073709486335)))
            (cv_if (cv_eq cv0 (cv$Num 16))
               (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 16))) (cv$Num 18446744073709551616))
                  (cv_word_and cv_w (cv$Num 18446744073692839935)))
               (cv_if (cv_eq cv0 (cv$Num 24))
                  (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 24))) (cv$Num 18446744073709551616))
                     (cv_word_and cv_w (cv$Num 18446744069431361535)))
                  (cv_if (cv_eq cv0 (cv$Num 32))
                     (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 32))) (cv$Num 18446744073709551616))
                        (cv_word_and cv_w (cv$Num 18446742978492891135)))
                     (cv_if (cv_eq cv0 (cv$Num 40))
                        (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 40))) (cv$Num 18446744073709551616))
                           (cv_word_and cv_w (cv$Num 18446463698244468735)))
                        (cv_if (cv_eq cv0 (cv$Num 48))
                           (cv_word_or
                              (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 48))) (cv$Num 18446744073709551616))
                              (cv_word_and cv_w (cv$Num 18374967954648334335)))
                           (cv_word_or
                              (cv_mod (cv_mul cv_b (cv_exp (cv$Num 2) (cv$Num 56))) (cv$Num 18446744073709551616))
                              (cv_word_and cv_w (cv$Num 72057594037927935)))))))))
         (cv_word_or cv_b (cv_word_and cv_w (cv$Num 18446744073709551360)))) -/
def cv_byte_set_byte' (cv_a : cv) (cv_b : cv) (cv_w : cv) (cv_be : cv) : cv :=
  let cv0 := cv_byte_byte_index' cv_a cv_be;
  cv_if (cv_sub cv0 (cv.Num 0))
    (cv_if (cv_eq cv0 (cv.Num 8))
      (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 8))) (cv.Num 18446744073709551616))
        (cv_word_and cv_w (cv.Num 18446744073709486335)))
      (cv_if (cv_eq cv0 (cv.Num 16))
        (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 16))) (cv.Num 18446744073709551616))
          (cv_word_and cv_w (cv.Num 18446744073692839935)))
        (cv_if (cv_eq cv0 (cv.Num 24))
          (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 24))) (cv.Num 18446744073709551616))
            (cv_word_and cv_w (cv.Num 18446744069431361535)))
          (cv_if (cv_eq cv0 (cv.Num 32))
            (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 32))) (cv.Num 18446744073709551616))
              (cv_word_and cv_w (cv.Num 18446742978492891135)))
            (cv_if (cv_eq cv0 (cv.Num 40))
              (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 40))) (cv.Num 18446744073709551616))
                (cv_word_and cv_w (cv.Num 18446463698244468735)))
              (cv_if (cv_eq cv0 (cv.Num 48))
                (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 48))) (cv.Num 18446744073709551616))
                  (cv_word_and cv_w (cv.Num 18374967954648334335)))
                (cv_word_or (cv_mod (cv_mul cv_b (cv_exp (cv.Num 2) (cv.Num 56))) (cv.Num 18446744073709551616))
                  (cv_word_and cv_w (cv.Num 72057594037927935)))))))))
    (cv_word_or cv_b (cv_word_and cv_w (cv.Num 18446744073709551360)))

/- HOL4: ∀cv_w cv_k cv_bs cv_be cv_a.
    cv_byte_bytes_to_word' cv_k cv_a cv_bs cv_w cv_be =
    cv_if (cv_sub cv_k (cv$Num 0))
      (cv_if (cv_ispair cv_bs)
         (cv_byte_set_byte' cv_a (cv_fst cv_bs)
            (cv_byte_bytes_to_word' (cv_sub cv_k (cv$Num 1))
               (cv_mod (cv_add cv_a (cv$Num 1)) (cv$Num 18446744073709551616)) (cv_snd cv_bs) cv_w cv_be) cv_be) cv_w)
      cv_w -/
def cv_byte_bytes_to_word' (cv_k : cv) (cv_a : cv) (cv_bs : cv) (cv_w : cv) (cv_be : cv) : cv :=
  cv_if (cv_sub cv_k (cv.Num 0))
    (cv_if (cv_ispair cv_bs)
      (cv_byte_set_byte' cv_a (cv_fst cv_bs)
        (cv_byte_bytes_to_word' (cv_sub cv_k (cv.Num 1)) (cv_mod (cv_add cv_a (cv.Num 1)) (cv.Num 18446744073709551616))
          (cv_snd cv_bs) cv_w cv_be)
        cv_be)
      cv_w)
    cv_w

/- HOL4: ∀cv_v cv_c cv_bs.
    cv_data_to_word_write_bytes cv_c cv_bs cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv_if (cv_eq (cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv$Num 0))
            (let
               cv0 =
                 cv_byte_bytes_to_word (cv_asm_arch_bytes (cv$Num 0)) (cv$Num 0) cv_bs
                   (cv_integer_word_i2w (cv_fst cv_v)) (cv_data_to_word_recordtype.config.seldef.be cv_c)
             in
               cv_if (cv_div cv0 (cv$Num 2147483648)) (cv_int_neg (cv_word_sub (cv$Num 0) cv0 (cv$Num 4294967296))) cv0)
            (let
               cv0 =
                 cv_byte_bytes_to_word' (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                   (cv$Num 0) cv_bs (cv_integer_word_i2w' (cv_fst cv_v))
                   (cv_data_to_word_recordtype.config.seldef.be cv_c)
             in
               cv_if (cv_div cv0 (cv$Num 9223372036854775808))
                 (cv_int_neg (cv_word_sub (cv$Num 0) cv0 (cv$Num 18446744073709551616))) cv0))
         (cv_data_to_word_write_bytes cv_c
            (cv_DROP (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) cv_bs) (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_data_to_word_write_bytes (cv_c : cv) (cv_bs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair
      (cv_if (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv.Num 0))
        (let cv0 :=
          cv_byte_bytes_to_word (cv_asm_arch_bytes (cv.Num 0)) (cv.Num 0) cv_bs (cv_integer_word_i2w (cv_fst cv_v))
            (backend_cv.cv_data_to_word_recordtype.config.seldef.be cv_c);
        cv_if (cv_div cv0 (cv.Num 2147483648)) (cv_int_neg (cv_word_sub (cv.Num 0) cv0 (cv.Num 4294967296))) cv0)
        (let cv0 :=
          cv_byte_bytes_to_word'
            (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 0) cv_bs
            (cv_integer_word_i2w' (cv_fst cv_v)) (backend_cv.cv_data_to_word_recordtype.config.seldef.be cv_c);
        cv_if (cv_div cv0 (cv.Num 9223372036854775808))
          (cv_int_neg (cv_word_sub (cv.Num 0) cv0 (cv.Num 18446744073709551616))) cv0))
      (cv_data_to_word_write_bytes cv_c
        (cv_DROP (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) cv_bs)
        (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_sh.
    cv_data_to_word_WordShiftVar64 cv_sh =
    cv_if (cv_lt (cv$Num 1) cv_sh)
      (cv_if (cv_lt (cv$Num 2) cv_sh)
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0))))))))))
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 64))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair cv_sh
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 1) (cv$Num 5)))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 3)
                              (cv_if (cv_eq cv_sh (cv$Num 2))
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 0) (cv$Num 63)))))
                                 (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))
      (cv$Pair (cv$Num 10)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 5)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 64))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair cv_sh (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 1) (cv$Num 5)))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3)
                           (cv_if (cv_eq cv_sh (cv$Num 2))
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Num 0) (cv$Num 63)))))
                              (cv$Pair (cv$Num 0) (cv$Num 0)))))))))) -/
def cv_data_to_word_WordShiftVar64 (cv_sh : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_sh)
    (cv_if (cv_lt (cv.Num 2) cv_sh)
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))))))))))
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 64))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair cv_sh (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 1) (cv.Num 5)))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 3)
                    (cv_if (cv_eq cv_sh (cv.Num 2))
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 63)))))
                      (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))
    (cv.Pair (cv.Num 10)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 5)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 64))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair cv_sh (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 1) (cv.Num 5)))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv_if (cv_eq cv_sh (cv.Num 2))
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 63)))))
                    (cv.Pair (cv.Num 0) (cv.Num 0))))))))))

/- HOL4: ∀cv_bits cv_sh cv_v cv_n.
    cv_data_to_word_ShiftVar cv_bits cv_sh cv_v cv_n =
    cv_if (cv_eq cv_sh (cv$Num 3))
      (let
         cv0 = cv_if (cv_sub cv_bits cv_n) cv_n (cv_mod cv_n cv_bits)
       in
         cv_if (cv_sub cv0 (cv$Num 0))
           (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 1) cv_v) (cv$Pair (cv$Num 0) cv0))))
           (cv$Pair (cv$Num 1) cv_v))
      (cv_if (cv_sub cv_n (cv$Num 0))
         (cv_if (cv_sub (cv$Num 1) (cv_lt cv_n cv_bits))
            (cv_if (cv_eq cv_sh (cv$Num 2))
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Pair (cv$Num 1) cv_v) (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 1))))))
               (cv$Pair (cv$Num 0) (cv$Num 0)))
            (cv$Pair (cv$Num 5) (cv$Pair cv_sh (cv$Pair (cv$Pair (cv$Num 1) cv_v) (cv$Pair (cv$Num 0) cv_n)))))
         (cv$Pair (cv$Num 1) cv_v)) -/
def cv_data_to_word_ShiftVar (cv_bits : cv) (cv_sh : cv) (cv_v : cv) (cv_n : cv) : cv :=
  cv_if (cv_eq cv_sh (cv.Num 3))
    (let cv0 := cv_if (cv_sub cv_bits cv_n) cv_n (cv_mod cv_n cv_bits);
    cv_if (cv_sub cv0 (cv.Num 0))
      (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 1) cv_v) (cv.Pair (cv.Num 0) cv0))))
      (cv.Pair (cv.Num 1) cv_v))
    (cv_if (cv_sub cv_n (cv.Num 0))
      (cv_if (cv_sub (cv.Num 1) (cv_lt cv_n cv_bits))
        (cv_if (cv_eq cv_sh (cv.Num 2))
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 1) cv_v) (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 1))))))
          (cv.Pair (cv.Num 0) (cv.Num 0)))
        (cv.Pair (cv.Num 5) (cv.Pair cv_sh (cv.Pair (cv.Pair (cv.Num 1) cv_v) (cv.Pair (cv.Num 0) cv_n)))))
      (cv.Pair (cv.Num 1) cv_v))

/- HOL4: ∀cv_sh cv_n.
    cv_data_to_word_WordShift64_on_32 cv_sh cv_n =
    cv_data_to_word_list_Seq
      (cv_if (cv_eq cv_sh (cv$Num 3))
         (let
            cv0 = cv_mod cv_n (cv$Num 64)
          in
            cv_if (cv_sub (cv$Num 32) cv0)
              (cv$Pair
                 (cv$Pair (cv$Num 3)
                    (cv$Pair (cv$Num 33)
                       (cv$Pair (cv$Num 4)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair
                                (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 11) (cv_sub (cv$Num 32) cv0))
                                (cv$Pair (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 13) cv0) (cv$Num 0)))))))
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 31)
                          (cv$Pair (cv$Num 4)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair
                                   (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 13) (cv_sub (cv$Num 32) cv0))
                                   (cv$Pair (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 11) cv0) (cv$Num 0)))))))
                    (cv$Num 0)))
              (cv$Pair
                 (cv$Pair (cv$Num 3)
                    (cv$Pair (cv$Num 33)
                       (cv$Pair (cv$Num 4)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair
                                (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 13) (cv_sub (cv$Num 64) cv0))
                                (cv$Pair
                                   (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 11) (cv_sub cv0 (cv$Num 32)))
                                   (cv$Num 0)))))))
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 31)
                          (cv$Pair (cv$Num 4)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair
                                   (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 11) (cv_sub (cv$Num 64) cv0))
                                   (cv$Pair
                                      (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 13)
                                         (cv_sub cv0 (cv$Num 32))) (cv$Num 0))))))) (cv$Num 0))))
         (cv_if (cv_sub (cv$Num 32) cv_n)
            (cv_if (cv_lt (cv$Num 1) cv_sh)
               (cv_if (cv_lt (cv$Num 2) cv_sh) (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair
                                    (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 11)
                                       (cv_sub (cv$Num 32) cv_n))
                                    (cv$Pair (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 13) cv_n)
                                       (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31) (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) cv_n)))
                        (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 0) cv_sh)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair
                                    (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 0) (cv$Num 11)
                                       (cv_sub (cv$Num 32) cv_n))
                                    (cv$Pair (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 13) cv_n) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31) (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) cv_n)))
                        (cv$Num 0)))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33) (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 13) cv_n)))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair
                                       (cv_data_to_word_ShiftVar (cv$Num 32) (cv$Num 1) (cv$Num 13)
                                          (cv_sub (cv$Num 32) cv_n))
                                       (cv$Pair (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) cv_n) (cv$Num 0)))))))
                        (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 1) cv_sh)
               (cv_if (cv_lt (cv$Num 2) cv_sh) (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) (cv_sub cv_n (cv$Num 32)))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31) (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) (cv$Num 32))))
                        (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 0) cv_sh)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 11) (cv_sub cv_n (cv$Num 32)))))
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0)))
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 33) (cv$Pair (cv$Num 0) (cv$Num 0))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31)
                              (cv_data_to_word_ShiftVar (cv$Num 32) cv_sh (cv$Num 13) (cv_sub cv_n (cv$Num 32)))))
                        (cv$Num 0))))))) -/
def cv_data_to_word_WordShift64_on_32 (cv_sh : cv) (cv_n : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv_if (cv_eq cv_sh (cv.Num 3))
      (let cv0 := cv_mod cv_n (cv.Num 64);
      cv_if (cv_sub (cv.Num 32) cv0)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 33)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 11) (cv_sub (cv.Num 32) cv0))
                    (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 13) cv0) (cv.Num 0)))))))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 31)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 13) (cv_sub (cv.Num 32) cv0))
                      (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 11) cv0) (cv.Num 0)))))))
            (cv.Num 0)))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 33)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 13) (cv_sub (cv.Num 64) cv0))
                    (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 11) (cv_sub cv0 (cv.Num 32)))
                      (cv.Num 0)))))))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 31)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 11) (cv_sub (cv.Num 64) cv0))
                      (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 13) (cv_sub cv0 (cv.Num 32)))
                        (cv.Num 0)))))))
            (cv.Num 0))))
      (cv_if (cv_sub (cv.Num 32) cv_n)
        (cv_if (cv_lt (cv.Num 1) cv_sh)
          (cv_if (cv_lt (cv.Num 2) cv_sh) (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 11) (cv_sub (cv.Num 32) cv_n))
                        (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 13) cv_n) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 31) (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) cv_n)))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 0) cv_sh)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 0) (cv.Num 11) (cv_sub (cv.Num 32) cv_n))
                        (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 13) cv_n) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 31) (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) cv_n)))
                (cv.Num 0)))
            (cv.Pair
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 33) (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 13) cv_n)))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) (cv.Num 1) (cv.Num 13) (cv_sub (cv.Num 32) cv_n))
                          (cv.Pair (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) cv_n) (cv.Num 0)))))))
                (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 1) cv_sh)
          (cv_if (cv_lt (cv.Num 2) cv_sh) (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) (cv_sub cv_n (cv.Num 32)))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31) (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) (cv.Num 32))))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 0) cv_sh)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 11) (cv_sub cv_n (cv.Num 32)))))
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Num 0)))
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 33) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31)
                    (cv_data_to_word_ShiftVar (cv.Num 32) cv_sh (cv.Num 13) (cv_sub cv_n (cv.Num 32)))))
                (cv.Num 0)))))))

/- HOL4: ∀cv_sh.
    cv_data_to_word_WordShiftVar64_on_32 cv_sh =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv_if (cv_eq cv_sh (cv$Num 3))
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 23)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 23) (cv$Pair (cv$Num 0) (cv$Num 64)))))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 23)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 64))
                              (cv$Pair (cv$Num 0)
                                 (cv_data_to_word_list_Seq
                                    (cv_APPEND
                                       (cv_if (cv_eq cv_sh (cv$Num 2)) (cv$Num 0)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 11) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 23) (cv$Pair (cv$Num 0) (cv$Num 63))))
                                          (cv$Num 0))))))))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 23)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 32))
                        (cv$Pair (cv$Num 0)
                           (cv_data_to_word_list_Seq
                              (cv$Pair (cv_data_to_word_WordShift64_on_32 cv_sh (cv$Num 32))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 11) (cv$Num 31))
                                             (cv$Pair (cv$Pair (cv$Num 13) (cv$Num 33)) (cv$Num 0)))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 23)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 32)) (cv$Num 0)))))))
                                       (cv$Num 0))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 33)
                     (cv_if (cv_eq cv_sh (cv$Num 0))
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13)) (cv$Pair (cv$Num 1) (cv$Num 23)))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13)) (cv$Pair (cv$Num 1) (cv$Num 23)))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                                      (cv$Pair (cv$Num 0) (cv$Num 1)))))
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 31))
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0))))))))
                                    (cv$Num 0))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 31)
                        (cv_if (cv_lt (cv$Num 1) cv_sh)
                           (cv_if (cv_lt (cv$Num 2) cv_sh)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11)) (cv$Pair (cv$Num 1) (cv$Num 23)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                                            (cv$Pair (cv$Num 0) (cv$Num 1)))))
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 31))
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0))))))))
                                          (cv$Num 0)))))
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair cv_sh
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11)) (cv$Pair (cv$Num 1) (cv$Num 23))))))
                           (cv_if (cv_lt (cv$Num 0) cv_sh)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair cv_sh
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11)) (cv$Pair (cv$Num 1) (cv$Num 23)))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11)) (cv$Pair (cv$Num 1) (cv$Num 23)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                                            (cv$Pair (cv$Num 0) (cv$Num 1)))))
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 31))
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0))))))))
                                          (cv$Num 0))))))))) (cv$Num 0))))) -/
def cv_data_to_word_WordShiftVar64_on_32 (cv_sh : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv_if (cv_eq cv_sh (cv.Num 3))
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 23)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0)))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 21)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 23) (cv.Pair (cv.Num 0) (cv.Num 64)))))))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 64))
                    (cv.Pair (cv.Num 0)
                      (cv_data_to_word_list_Seq
                        (cv_APPEND
                          (cv_if (cv_eq cv_sh (cv.Num 2)) (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 0) (cv.Num 0))))
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                (cv.Num 0))))
                          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 23) (cv.Pair (cv.Num 0) (cv.Num 63))))
                            (cv.Num 0))))))))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 23)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 32))
                (cv.Pair (cv.Num 0)
                  (cv_data_to_word_list_Seq
                    (cv.Pair (cv_data_to_word_WordShift64_on_32 cv_sh (cv.Num 32))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 11) (cv.Num 31))
                              (cv.Pair (cv.Pair (cv.Num 13) (cv.Num 33)) (cv.Num 0)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 23)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0)))))))
                          (cv.Num 0))))))))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 33)
              (cv_if (cv_eq cv_sh (cv.Num 0))
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13)) (cv.Pair (cv.Num 1) (cv.Num 23)))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13)) (cv.Pair (cv.Num 1) (cv.Num 23)))))
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11)) (cv.Pair (cv.Num 0) (cv.Num 1)))))
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 31))
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0))))))))
                        (cv.Num 0))))))))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 31)
                (cv_if (cv_lt (cv.Num 1) cv_sh)
                  (cv_if (cv_lt (cv.Num 2) cv_sh)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Num 23)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13)) (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 31))
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0))))))))
                            (cv.Num 0)))))
                    (cv.Pair (cv.Num 5)
                      (cv.Pair cv_sh (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Num 23))))))
                  (cv_if (cv_lt (cv.Num 0) cv_sh)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair cv_sh (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Num 23)))))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Num 23)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13)) (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 31))
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0))))))))
                            (cv.Num 0)))))))))
            (cv.Num 0)))))

/- HOL4: ∀cv_opw.
    cv_data_to_word_WordOp64_on_32 cv_opw =
    cv_if (cv_lt (cv$Num 1) cv_opw)
      (cv_if (cv_lt (cv$Num 2) cv_opw)
         (cv_if (cv_lt (cv$Num 3) cv_opw)
            (cv_data_to_word_list_Seq
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 29) (cv$Pair (cv$Num 0) (cv$Num 1))))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 27)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 33) (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 27) (cv$Num 29)))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 27)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1)))
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21)) (cv$Num 0)))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 11) (cv$Pair (cv$Num 27) (cv$Num 29)))))))
                              (cv$Num 0)))))))
            (cv_data_to_word_list_Seq
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 29) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 27) (cv$Pair (cv$Num 0) (cv$Num 0))))
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 33) (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 23) (cv$Num 29)))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 11) (cv$Pair (cv$Num 21) (cv$Num 29)))))))
                           (cv$Num 0)))))))
         (cv_data_to_word_list_Seq
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 29) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 27) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21)) (cv$Num 0))))))) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 0) cv_opw)
         (cv_data_to_word_list_Seq
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 29) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 27) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21)) (cv$Num 0))))))) (cv$Num 0))))))
         (cv_data_to_word_list_Seq
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 29) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 27) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 33)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 13))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 23)) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 31)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 21)) (cv$Num 0))))))) (cv$Num 0))))))) -/
def cv_data_to_word_WordOp64_on_32 (cv_opw : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_opw)
    (cv_if (cv_lt (cv.Num 2) cv_opw)
      (cv_if (cv_lt (cv.Num 3) cv_opw)
        (cv_data_to_word_list_Seq
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 29) (cv.Pair (cv.Num 0) (cv.Num 1))))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 27)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1)))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 33) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 27) (cv.Num 29)))))))
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 27)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1)))
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21)) (cv.Num 0)))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 27) (cv.Num 29)))))))
                    (cv.Num 0)))))))
        (cv_data_to_word_list_Seq
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 29) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 27) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 33) (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 23) (cv.Num 29)))))))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 21) (cv.Num 29)))))))
                  (cv.Num 0)))))))
      (cv_data_to_word_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 29) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 27) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21)) (cv.Num 0)))))))
                (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 0) cv_opw)
      (cv_data_to_word_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 29) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 27) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21)) (cv.Num 0)))))))
                (cv.Num 0))))))
      (cv_data_to_word_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 29) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 27) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 33)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 13))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 23)) (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 31)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21)) (cv.Num 0)))))))
                (cv.Num 0)))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_WordCopySub_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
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
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0)))))))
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
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                (cv$Num 0)))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 1)))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))))
                                                (cv$Pair (cv$Num 8)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 44))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                            (cv$Num 0))))))))))))))))))) -/
def cv_data_to_word_WordCopySub_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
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
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 1)))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 44))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                        (cv.Num 0)))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_WordCopyLoop_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 43))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                              (cv$Num 0)))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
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
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_mul (cv$Num 2)
                                                               (cv_asm_arch_bytes
                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                     cv_c)))) (cv$Num 0))))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_mul (cv$Num 3)
                                                                     (cv_asm_arch_bytes
                                                                        (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                           cv_c)))) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_mul (cv$Num 4)
                                                                           (cv_asm_arch_bytes
                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                 cv_c)))) (cv$Num 0))))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 11)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv_mul (cv$Num 5)
                                                                                 (cv_asm_arch_bytes
                                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                       cv_c)))) (cv$Num 0))))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 6)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                              (cv$Num 0))))) (cv$Num 1)))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_asm_arch_bytes
                                                                                          (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                             cv_c))) (cv$Num 0)))))
                                                                        (cv$Num 3)))
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 6)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv_mul (cv$Num 2)
                                                                                                (cv_asm_arch_bytes
                                                                                                   (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                      cv_c))))
                                                                                          (cv$Num 0))))) (cv$Num 5)))
                                                                        (cv$Pair (cv$Num 9)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 6)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 6))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv_mul (cv$Num 3)
                                                                                                      (cv_asm_arch_bytes
                                                                                                         (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                            cv_c))))
                                                                                                (cv$Num 0)))))
                                                                                    (cv$Num 7)))
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 6)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Num 6))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv_mul
                                                                                                            (cv$Num 4)
                                                                                                            (cv_asm_arch_bytes
                                                                                                               (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                  cv_c))))
                                                                                                      (cv$Num 0)))))
                                                                                          (cv$Num 9)))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 6)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 4)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Num 6))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv_mul
                                                                                                                  (cv$Num
                                                                                                                     5)
                                                                                                                  (cv_asm_arch_bytes
                                                                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                        cv_c))))
                                                                                                            (cv$Num 0)))))
                                                                                                (cv$Num 11)))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     2))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Num
                                                                                                                        12))
                                                                                                                  (cv$Num
                                                                                                                     0)))))))
                                                                                                (cv$Pair (cv$Num 9)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 4)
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
                                                                                                                           4))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv_mul
                                                                                                                              (cv$Num
                                                                                                                                 6)
                                                                                                                              (cv_asm_arch_bytes
                                                                                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                    cv_c))))
                                                                                                                        (cv$Num
                                                                                                                           0)))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     6)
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
                                                                                                                                 6))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv_mul
                                                                                                                                    (cv$Num
                                                                                                                                       6)
                                                                                                                                    (cv_asm_arch_bytes
                                                                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                          cv_c))))
                                                                                                                              (cv$Num
                                                                                                                                 0)))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 8)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Num
                                                                                                                           42))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    4)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       6)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          8)
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))
                                                                                                                        (cv$Num
                                                                                                                           0))))))))))))))))))))))))))))))))))))))) -/
def cv_data_to_word_WordCopyLoop_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 12))
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 43))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                    (cv.Num 0)))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_asm_arch_bytes
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv_mul (cv.Num 2)
                                          (cv_asm_arch_bytes
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                      (cv.Num 0))))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 7)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_mul (cv.Num 3)
                                              (cv_asm_arch_bytes
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                          (cv.Num 0))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv_mul (cv.Num 4)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))))
                                              (cv.Num 0))))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 11)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv_mul (cv.Num 5)
                                                      (cv_asm_arch_bytes
                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                          cv_c))))
                                                  (cv.Num 0))))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 6)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))))
                                            (cv.Num 1)))
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 0)
                                                          (cv_asm_arch_bytes
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                              cv_c)))
                                                        (cv.Num 0)))))
                                                (cv.Num 3)))
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 6)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 0)
                                                              (cv_mul (cv.Num 2)
                                                                (cv_asm_arch_bytes
                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                    cv_c))))
                                                            (cv.Num 0)))))
                                                    (cv.Num 5)))
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 6)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv_mul (cv.Num 3)
                                                                    (cv_asm_arch_bytes
                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))))
                                                                (cv.Num 0)))))
                                                        (cv.Num 7)))
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 6)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 4)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv_mul (cv.Num 4)
                                                                        (cv_asm_arch_bytes
                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                            cv_c))))
                                                                    (cv.Num 0)))))
                                                            (cv.Num 9)))
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 6)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 4)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv_mul (cv.Num 5)
                                                                            (cv_asm_arch_bytes
                                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                cv_c))))
                                                                        (cv.Num 0)))))
                                                                (cv.Num 11)))
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 2)
                                                                    (cv.Pair (cv.Num 4)
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 12))
                                                                            (cv.Num 0)))))))
                                                                (cv.Pair (cv.Num 9)
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 4)
                                                                        (cv.Pair (cv.Num 4)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv_mul (cv.Num 6)
                                                                                    (cv_asm_arch_bytes
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv_c))))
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
                                                                                      (cv_mul (cv.Num 6)
                                                                                        (cv_asm_arch_bytes
                                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                            cv_c))))
                                                                                    (cv.Num 0)))))))
                                                                        (cv.Pair (cv.Num 8)
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 42))
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 2)
                                                                                    (cv.Pair (cv.Num 4)
                                                                                      (cv.Pair (cv.Num 6)
                                                                                        (cv.Pair (cv.Num 8)
                                                                                          (cv.Num 0))))))
                                                                                (cv.Num
                                                                                  0)))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_WordCopyAdd_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 1)))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))))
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
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 43))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                            (cv$Num 0))))))))))))))))))) -/
def cv_data_to_word_WordCopyAdd_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 1)))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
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
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                            (cv.Num 0)))))))
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 43))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                        (cv.Num 0)))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_WordCopy_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                       (cv$Pair (cv$Num 0)
                                          (cv_sub
                                             (cv_asm_arch_shift
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1))))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Num 0)))))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 6)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                           (cv$Num 0)))))))
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 44))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 6)
                                                                                 (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                                     (cv$Num 0)))))))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 43))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                                              (cv$Num 0)))))
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 42))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                                              (cv$Num 0))))))))))))))))))))))))) -/
def cv_data_to_word_WordCopy_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                          (cv.Pair (cv.Num 0)
                            (cv_sub
                              (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 1))))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Num 0)))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                            (cv.Pair
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 6)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 44))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Num 4)
                                                    (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                              (cv.Num 0)))))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 43))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                                    (cv.Num 0)))))
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 42))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                                    (cv.Num 0)))))))))))))))))))))))))

/- HOL4: ∀cv_conf.
    cv_data_to_word_tag_mask cv_conf =
    (let
       cv0 =
         cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
           (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)
     in
       cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 2) cv0)) (cv$Num 0) (cv_sub (cv_exp (cv$Num 2) cv0) (cv$Num 4))) -/
def cv_data_to_word_tag_mask (cv_conf : cv) : cv :=
  let cv0 :=
    cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
      (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf);
  cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 2) cv0)) (cv.Num 0) (cv_sub (cv_exp (cv.Num 2) cv0) (cv.Num 4))

/- HOL4: ∀cv.
    cv_data_to_word_Sub_code cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Num 2))))
         (cv$Pair (cv$Num 8)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0)))))
                     (cv$Num 0)))))) -/
def cv_data_to_word_Sub_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))))
      (HOL.cv.Pair (HOL.cv.Num 8)
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 12))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 0)))))
              (HOL.cv.Num 0))))))

end backend_word_cv
